import Tri.Lower
import Tri.Upper

namespace Tri

def Seven (a b : Int) : Prop :=
  a%7 ≠ 0 ∧ ((b-2*a)%7 = 0 ∨ (b-4*a)%7 = 0)

instance (a b : Int) : Decidable (Seven a b) := by unfold Seven; infer_instance

set_option maxHeartbeats 3000000 in
private theorem residues (a b : Int) :
    a%7 ≠ 0 ∧ b%7 ≠ 0 ∧ (a+b)%7 ≠ 0 ∧ (b-a)%7 ≠ 0 ∧
    (2*a+b)%7 ≠ 0 ∧ (a+2*b)%7 ≠ 0 ↔ Seven a b := by
  unfold Seven
  have e : a%7=0 ∨ a%7=1 ∨ a%7=2 ∨ a%7=3 ∨ a%7=4 ∨ a%7=5 ∨ a%7=6 := by omega
  have f : b%7=0 ∨ b%7=1 ∨ b%7=2 ∨ b%7=3 ∨ b%7=4 ∨ b%7=5 ∨ b%7=6 := by omega
  rcases e with e|e|e|e|e|e|e <;> rcases f with f|f|f|f|f|f|f <;> omega

theorem good_iff (a b : Int) : Good a b ↔ Seven a b := by
  rw [← residues]
  constructor
  · intro h
    exact ⟨h a (by unfold Gap; omega),h b (by unfold Gap; omega),
      h (a+b) (by unfold Gap; omega), h (b-a) (by unfold Gap; omega),
      h (2*a+b) (by unfold Gap; omega),h (a+2*b) (by unfold Gap; omega)⟩
  · intro h d hd
    unfold Gap at hd
    omega

def value (a b : Int) : Nat := if b=3 then 9 else if Seven a b then 7 else 8

theorem primitive_exact {a b : Int} (ha : 0 < a) (hab : a < b) (hp : Primitive a b) :
    Exact a b (value a b) := by
  unfold value
  split
  · subst b; exact nine_exact ha hab
  · rename_i hb
    have eq := (seven_iff ha hab hp).trans (good_iff a b)
    split
    · rename_i e
      exact ⟨eq.mpr e, fun _ h => seven_lower ha hab h⟩
    · rename_i e
      refine ⟨eight_upper ha hab hp hb,fun n hn => ?_⟩
      have : ¬ n ≤ 7 := fun h => e (eq.mp (can_mono hn h))
      omega

private theorem scale_edge {g a b x y : Int} (h : Edge a b x y) :
    Edge (g*a) (g*b) (g*x) (g*y) := by
  unfold Edge at *
  grind

private theorem quotient_edge {g a b x y : Int} (hg : 0 < g)
    (h : Edge (g*a) (g*b) x y) :
    Edge a b (x/g) (y/g) ∧ y = x + g*(y/g-x/g) := by
  have e : ∃ d, y=x+g*d ∧ (d=a ∨ d= -a ∨ d=b ∨ d= -b ∨ d=a+b ∨ d= -(a+b)) := by
    rcases h with h|h|h|h|h|h
    · exact ⟨a,by grind⟩
    · exact ⟨-a,by grind⟩
    · exact ⟨b,by grind⟩
    · exact ⟨-b,by grind⟩
    · exact ⟨a+b,by grind⟩
    · exact ⟨-(a+b),by grind⟩
  obtain ⟨d,rfl,hd⟩ := e
  rw [Int.add_mul_ediv_left _ _ (by omega : g ≠ 0)]
  unfold Edge
  grind

theorem scale_can {g a b : Int} (hg : 0 < g) (k : Nat) :
    Can (g*a) (g*b) k ↔ Can a b k := by
  constructor
  · rintro ⟨c,hc,h⟩
    refine ⟨fun x => c (g*x), fun _ => hc _, fun x y hs => h _ _ ?_⟩
    refine ⟨fun e => hs.1 (Int.eq_of_mul_eq_mul_left (by omega : g ≠ 0) e), ?_⟩
    rcases hs.2 with he|⟨z,e,f⟩
    · exact .inl (scale_edge he)
    · exact .inr ⟨g*z,scale_edge e,scale_edge f⟩
  · rintro ⟨c,hc,h⟩
    refine ⟨fun x => c (x/g),fun _ => hc _,fun x y hs => h _ _ ?_⟩
    obtain ⟨hne,he|⟨z,e,f⟩⟩ := hs
    · obtain ⟨e,u⟩ := quotient_edge hg he
      exact ⟨by grind,.inl e⟩
    · obtain ⟨ez,u⟩ := quotient_edge hg e
      obtain ⟨ey,v⟩ := quotient_edge hg f
      exact ⟨by grind,.inr ⟨z/g,ez,ey⟩⟩

/-- Normalize by the gcd, including the disconnected case. -/
theorem all_pairs (a b : Nat) (ha : 0 < a) (hab : a < b) :
    Exact a b (value (a / Nat.gcd a b : Nat) (b / Nat.gcd a b : Nat)) := by
  let g := Nat.gcd a b
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have da : g ∣ a := Nat.gcd_dvd_left a b
  have db : g ∣ b := Nat.gcd_dvd_right a b
  have ea := Nat.mul_div_cancel' da
  have eb := Nat.mul_div_cancel' db
  have hl : 0 < a/g := Nat.div_pos (Nat.le_of_dvd ha da) hg
  have hr : a/g < b/g := Nat.lt_of_mul_lt_mul_left (by rw [ea,eb]; exact hab : g*(a/g) < g*(b/g))
  have hp : Nat.gcd (a/g) (b/g) = 1 := by rw [Nat.gcd_div da db]; exact Nat.div_self hg
  have ex := primitive_exact (by omega : 0 < ((a/g : Nat):Int))
    (by omega : ((a/g : Nat):Int) < ((b/g : Nat):Int)) (primitive_of_gcd hp)
  have e : ∀ k, Can a b k ↔ Can (a/g : Nat) (b/g : Nat) k := by
    intro k
    have t := scale_can (a := (a/g : Nat)) (b := (b/g : Nat)) (by omega : (0:Int) < g) k
    rw [← Int.natCast_mul,← Int.natCast_mul,ea,eb] at t
    exact t
  exact ⟨(e _).mpr ex.1, fun n hn => ex.2 n ((e n).mp hn)⟩

/-- The first open problem in Section 6 of arXiv:1602.09111. -/
theorem original (t : Int) (ht : 3 ≤ t) :
    Exact 1 t (if t=3 then 9 else if t%7=2 ∨ t%7=4 then 7 else 8) := by
  have h := primitive_exact (by decide : (0:Int) < 1) (by omega : 1 < t)
    ⟨1,0,by simp⟩
  have e : Seven 1 t ↔ t%7=2 ∨ t%7=4 := by unfold Seven; omega
  simpa only [value, e] using h

end Tri
