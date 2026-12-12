import Std

namespace Tri

/-- Edges with step lengths a, b and a+b, in either direction. -/
def Edge (a b x y : Int) : Prop :=
  y = x+a ∨ y = x-a ∨ y = x+b ∨ y = x-b ∨ y = x+(a+b) ∨ y = x-(a+b)

/-- The graph square, with loops excluded even for returning walks. -/
def Square (a b x y : Int) : Prop :=
  x ≠ y ∧ (Edge a b x y ∨ ∃ z : Int, Edge a b x z ∧ Edge a b z y)

def Proper (a b : Int) (k : Nat) (c : Int → Int) : Prop :=
  (∀ x, 0 ≤ c x ∧ c x < k) ∧ ∀ x y, Square a b x y → c x ≠ c y

def Can (a b : Int) (k : Nat) : Prop := ∃ c, Proper a b k c

def Exact (a b : Int) (k : Nat) : Prop :=
  Can a b k ∧ ∀ n, Can a b n → k ≤ n

def Gap (a b d : Int) : Prop :=
  d = a ∨ d = b ∨ d = a+b ∨ d = b-a ∨ d = 2*a ∨ d = 2*b ∨
  d = 2*a+b ∨ d = a+2*b ∨ d = 2*(a+b)

theorem gap_pos {a b d : Int} (ha : 0 < a) (hab : a < b) (hd : Gap a b d) :
    0 < d := by unfold Gap at hd; omega

theorem square_of_gap {a b d : Int} (ha : 0 < a) (hab : a < b) (hd : Gap a b d)
    (x : Int) : Square a b x (x+d) := by
  have h := gap_pos ha hab hd
  refine ⟨by omega, ?_⟩
  rcases hd with h|h|h|h|h|h|h|h|h
  · left; unfold Edge; omega
  · left; unfold Edge; omega
  · left; unfold Edge; omega
  · right; exact ⟨x+b, by unfold Edge; omega, by unfold Edge; omega⟩
  · right; exact ⟨x+a, by unfold Edge; omega, by unfold Edge; omega⟩
  · right; exact ⟨x+b, by unfold Edge; omega, by unfold Edge; omega⟩
  · right; exact ⟨x+a, by unfold Edge; omega, by unfold Edge; omega⟩
  · right; exact ⟨x+b, by unfold Edge; omega, by unfold Edge; omega⟩
  · right; exact ⟨x+(a+b), by unfold Edge; omega, by unfold Edge; omega⟩

set_option maxHeartbeats 1000000 in
theorem gap_of_square {a b x y : Int} (h : Square a b x y) :
    Gap a b (y-x) ∨ Gap a b (x-y) := by
  obtain ⟨h, e|⟨z,e,f⟩⟩ := h
  · unfold Gap; unfold Edge at e; omega
  · unfold Gap
    rcases e with e|e|e|e|e|e <;> rcases f with f|f|f|f|f|f <;> omega

theorem proper_of_gap {a b : Int} {k : Nat} {c : Int → Int}
    (hc : ∀ x, 0 ≤ c x ∧ c x < k)
    (hg : ∀ x d, Gap a b d → c x ≠ c (x+d)) : Proper a b k c := by
  refine ⟨hc, fun x y h => ?_⟩
  rcases gap_of_square h with e|e
  · simpa only [show x+(y-x) = y by omega] using hg x _ e
  · simpa only [show y+(x-y) = x by omega] using Ne.symm (hg y _ e)

theorem can_mono {a b : Int} {j k : Nat} (hj : Can a b j) (h : j ≤ k) :
    Can a b k := by
  obtain ⟨c,hc,hg⟩ := hj
  exact ⟨c,fun x => by have := hc x; omega,hg⟩

/-- Bézout via Euclidean induction. -/
theorem bezout (x y : Nat) : ∃ u v : Int, u*x + v*y = (x.gcd y : Int) := by
  induction x, y using Nat.gcd.induction with
  | H0 y => exact ⟨0,1,by simp⟩
  | H1 x y _ ih =>
    obtain ⟨u,v,h⟩ := ih
    refine ⟨v-u*(y/x : Nat), u, ?_⟩
    have e : ((y%x : Nat) : Int) = (y:Int) - ((y/x : Nat) : Int) * x := by
      have q := congrArg (fun n : Nat => (n : Int)) (Nat.mod_add_div y x)
      rw [Int.natCast_add, Int.natCast_mul, Int.mul_comm] at q
      omega
    rw [Nat.gcd_rec, ← h, e]
    grind

def Primitive (a b : Int) : Prop := ∃ u v : Int, u*a + v*b = 1

theorem primitive_of_gcd {a b : Nat} (h : Nat.gcd a b = 1) : Primitive a b := by
  obtain ⟨u,v,e⟩ := bezout a b
  exact ⟨u,v,by rw [e,h]; rfl⟩

end Tri
