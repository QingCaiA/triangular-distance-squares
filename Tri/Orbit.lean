import Tri.Lower

namespace Tri

/-- On the window of length 7(a+b), the two local shifts force constancy
    on residue classes modulo 7. A forward step by 7a wraps by subtracting 7b. -/
theorem window_period {a b : Int} (ha : 0 < a) (hab : a < b) (hp : Primitive a b)
    (f : Int → Int)
    (h : ∀ x : Int, 0 ≤ x → x < 7*b → f (x+7*a) = f x ∧ f (x+7*b) = f x)
    (x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) (hx' : x < 7*(a+b))
    (hy' : y < 7*(a+b)) (he : x%7 = y%7) : f x = f y := by
  let L := 7*(a+b)
  let g := fun t : Int => f (t%L)
  have wrap : ∀ t : Int, (t+L)%L = t%L := by
    intro t
    simp
  have pa : Period g (7*a) := by
    intro t
    have lo := Int.emod_nonneg t (b := L) (by unfold L; omega)
    have hi := Int.emod_lt_of_pos t (b := L) (by unfold L; omega)
    change f ((t+7*a)%L) = f (t%L)
    rw [← Int.emod_add_emod t L (7*a)]
    by_cases e : t%L < 7*b
    · rw [Int.emod_eq_of_lt (by omega) (by unfold L at *; omega)]
      exact (h _ lo e).1
    · have w : t%L + 7*a = t%L - 7*b + L := by unfold L; omega
      have low : 0 ≤ t%L - 7*b := by omega
      have high : t%L - 7*b < 7*b := by unfold L at *; omega
      rw [w, wrap, Int.emod_eq_of_lt low (by omega)]
      simpa using (h _ low high).2.symm
  have pb : Period g (7*b) := by
    intro t
    rw [← pa (t+7*b), show t+7*b+7*a = t+L by unfold L; omega]
    exact congrArg f (wrap t)
  have p : Period g 7 := by
    obtain ⟨u,v,huv⟩ := hp
    intro t
    rw [show t+7 = t+u*(7*a)+v*(7*b) by grind, Period.mul pb v, Period.mul pa u]
  have eq := Period.mul p ((x-y)/7) y
  rw [show y + (x-y)/7*7 = x by omega] at eq
  simpa only [g, L, Int.emod_eq_of_lt hx hx', Int.emod_eq_of_lt hy hy'] using eq

end Tri
