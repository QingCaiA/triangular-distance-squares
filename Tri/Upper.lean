import Tri.Graph

namespace Tri

/-- Positions at offset d are separated if some representative lies in a safe arc. -/
def Safe (q w : Int) : Prop := ∃ j : Int, q ≤ w-8*q*j ∧ w-8*q*j ≤ 7*q

def Slope (a b p q : Int) : Prop := 0 < q ∧ ∀ d, Gap a b d → Safe q (p*d)

def paint (p q x : Int) : Int := (p*x/q)%8

private theorem nonzero_arc {q z w : Int} (hq : 0 < q)
    (hs : Safe q (w-z)) : (z/q)%8 ≠ (w/q)%8 := by
  obtain ⟨j,h₁,h₂⟩ := hs
  intro h
  let k := (w/q)/8 - (z/q)/8 - j
  have hk : w/q - z/q = 8*(k+j) := by unfold k; omega
  have e : w-z-8*q*j = 8*(q*k) + w%q - z%q := by
    have ew := Int.emod_add_mul_ediv w q
    have ez := Int.emod_add_mul_ediv z q
    have h' := congrArg (fun t => q*t) hk
    grind
  have w₁ := Int.emod_nonneg w (by omega : q ≠ 0)
  have z₁ := Int.emod_nonneg z (by omega : q ≠ 0)
  have w₂ := Int.emod_lt_of_pos w hq
  have z₂ := Int.emod_lt_of_pos z hq
  by_cases h' : k ≤ 0
  · have := Int.mul_le_mul_of_nonneg_left h' (Int.le_of_lt hq); omega
  · have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) (Int.le_of_lt hq); omega

theorem slope_proper {a b p q : Int} (h : Slope a b p q) :
    Proper a b 8 (paint p q) := by
  apply proper_of_gap
  · intro x; unfold paint; omega
  · intro x d hd
    apply nonzero_arc h.1
    rw [Int.mul_add, show p*x+p*d-p*x=p*d by omega]
    exact h.2 d hd

private theorem Safe.neg {q w : Int} (h : Safe q w) : Safe q (-w) := by
  obtain ⟨j,h₁,h₂⟩ := h
  refine ⟨-j-1, ?_⟩
  rw [Int.mul_sub, Int.mul_neg, Int.mul_one]
  omega

private theorem Slope.swap {a b p q : Int} (h : Slope a b p q) :
    Slope b a p q := by
  refine ⟨h.1, fun d hd => ?_⟩
  by_cases h' : d = a-b
  · have g := (h.2 (-d) (by unfold Gap; omega)).neg
    simpa only [Int.mul_neg, Int.neg_neg] using g
  · apply h.2; unfold Gap at *; omega

/-- The segment (z/q,1-z/q) on a circle of length 8. -/
private theorem segment {a b p q z u v : Int}
    (hq : 0 < q) (lo : 3*q ≤ z) (hi : 2*z ≤ 7*q)
    (h₁ : p*a = z+8*q*u) (h₂ : p*b = q-z+8*q*v) : Slope a b p q := by
  refine ⟨hq, fun d hd => ?_⟩
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨u, by omega⟩
  · exact ⟨v-1, by rw [Int.mul_sub, Int.mul_one]; omega⟩
  · exact ⟨u+v, by simp only [Int.mul_add]; omega⟩
  · exact ⟨v-u-1, by simp only [Int.mul_sub, Int.mul_one]; omega⟩
  · exact ⟨2*u, by grind⟩
  · exact ⟨2*v-1, by grind⟩
  · exact ⟨2*u+v, by grind⟩
  · exact ⟨u+2*v-1, by grind⟩
  · exact ⟨2*(u+v), by grind⟩

private theorem hit_segment {a b : Int} (hs : 0 < a+b) (hp : Primitive a b)
    (h : 2*((a-3*(a+b))%8) ≤ a+b) : ∃ p, Slope a b p (a+b) := by
  obtain ⟨u,v,huv⟩ := hp
  let j := -((a-3*(a+b))/8)
  let z := a+8*j
  have hl : 3*(a+b) ≤ z := by unfold z j; omega
  have hr : 2*z ≤ 7*(a+b) := by unfold z j; omega
  have hu := congrArg (fun t => j*t) huv
  refine ⟨1+8*j*(u-v), segment hs hl hr (u := -j*v) (v := j*u) ?_ ?_⟩ <;>
    unfold z <;> grind

private theorem safe_of_mod {q w : Int} (h : q ≤ w%(8*q) ∧ w%(8*q) ≤ 7*q) :
    Safe q w := by
  exact ⟨w/(8*q), by have := Int.emod_add_mul_ediv w (8*q); omega⟩

private theorem small₁ : Slope 3 4 56 15 := by
  refine ⟨by decide, fun d hd => ?_⟩
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> apply safe_of_mod <;> decide

private theorem small₂ : Slope 1 8 32 15 := by
  refine ⟨by decide, fun d hd => ?_⟩
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> apply safe_of_mod <;> decide

set_option maxHeartbeats 1500000 in
private theorem cover {a b : Int} (ha : 0 < a) (hab : a < b) (hb : b ≠ 3) :
    2*((a-3*(a+b))%8) ≤ a+b ∨ 2*((b-3*(b+a))%8) ≤ b+a ∨
    (a=3 ∧ b=4) ∨ (a=1 ∧ b=8) := by
  by_cases hl : 14 ≤ a+b
  · omega
  have e : a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl <;>
    have f : b=2 ∨ b=4 ∨ b=5 ∨ b=6 ∨ b=7 ∨ b=8 ∨ b=9 ∨ b=10 ∨ b=11 ∨ b=12 := by omega
  all_goals rcases f with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

theorem slope_exists {a b : Int} (ha : 0 < a) (hab : a < b) (hp : Primitive a b)
    (hb : b ≠ 3) : ∃ p q, (q = a+b ∨ (q = 15 ∧ (p = 56 ∨ p = 32))) ∧ Slope a b p q := by
  rcases cover ha hab hb with h|h|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · obtain ⟨p,hp'⟩ := hit_segment (by omega : 0 < a+b) hp h
    exact ⟨p,a+b,.inl rfl,hp'⟩
  · obtain ⟨u,v,e⟩ := hp
    obtain ⟨p,hp'⟩ := hit_segment (by omega : 0 < b+a) ⟨v,u,by omega⟩ h
    exact ⟨p,b+a,.inl (Int.add_comm ..),hp'.swap⟩
  · exact ⟨56,15,.inr ⟨rfl,.inl rfl⟩,small₁⟩
  · exact ⟨32,15,.inr ⟨rfl,.inr rfl⟩,small₂⟩

theorem eight_upper {a b : Int} (ha : 0 < a) (hab : a < b) (hp : Primitive a b)
    (hb : b ≠ 3) : Can a b 8 := by
  obtain ⟨p,q,_,h⟩ := slope_exists ha hab hp hb
  exact ⟨_,slope_proper h⟩

end Tri
