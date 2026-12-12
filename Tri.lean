import Tri.MultiLower

namespace Tri

/-- Every primitive pair outside b=3 admits a short periodic 8-colouring. -/
theorem short_period {a b : Int} (ha : 0 < a) (hab : a < b) (hp : Primitive a b)
    (hb : b ≠ 3) :
    ∃ c r, Proper a b 8 c ∧ Period c r ∧ 0 < r ∧ r ≤ 8*(a+b) := by
  obtain ⟨p,q,hq,h⟩ := slope_exists ha hab hp hb
  rcases hq with e|⟨rfl,rfl|rfl⟩
  · have pos := h.1
    refine ⟨_,8*q,slope_proper h,?_,by omega,by omega⟩
    intro x
    unfold paint
    rw [show p*(x+8*q)=p*x+q*(8*p) by grind,
      Int.add_mul_ediv_left _ _ (by omega : q ≠ 0)]
    omega
  · refine ⟨_,15,slope_proper h,?_,by omega,by omega⟩
    intro x; unfold paint
    rw [show 56*(x+15)=56*x+15*56 by omega, Int.add_mul_ediv_left _ _ (by decide : (15:Int) ≠ 0)]
    omega
  · refine ⟨_,15,slope_proper h,?_,by omega,by omega⟩
    intro x; unfold paint
    rw [show 32*(x+15)=32*x+15*32 by omega, Int.add_mul_ediv_left _ _ (by decide : (15:Int) ≠ 0)]
    omega

private theorem singleton_multi {a b : Int} {p : Nat} (h : Can a b p) :
    Multi a b p 1 := by
  obtain ⟨c,hc,e⟩ := h
  refine ⟨by decide,by have := hc 0; omega, fun x => [c x],by simp,by simp,?_,?_⟩
  · intro x t ht; simp at ht; subst t; exact hc _
  · intro x y he t hx hy
    simp at hx hy
    exact e _ _ he (hx.symm.trans hy)

/-- Two-sided bounds for the excess over seven, stated with integer products.
No periodicity is assumed in the universal lower bound. -/
theorem multi_bounds {a b : Int} (ha : 0 < a) (hab : a < b)
    (hp : Primitive a b) (hn : ¬ Seven a b) :
    (∀ p q, Multi a b p q → 7*q ≤ (12*a+19*b-1)*(p-7*q)) ∧
    (∃ p q, Multi a b p q ∧ (a+b)*(p-7*q) ≤ 21*q) := by
  constructor
  · intro p q h
    have e := multi_lower ha hab hp hn h
    rw [Int.sub_mul,Int.one_mul]; omega
  · by_cases hs : a+b ≤ 21
    · by_cases hb : b = 3
      · subst b; exact ⟨9,1,singleton_multi (nine_exact ha hab).1,by omega⟩
      · exact ⟨8,1,singleton_multi (eight_upper ha hab hp hb),by omega⟩
    · refine ⟨_,_,multi_upper ha hab hp,?_⟩
      let p := 2*a+3*b
      have le : p-7*(p/7) ≤ 6 := by omega
      have e := Int.mul_le_mul_of_nonneg_left le (by omega : 0 ≤ a+b)
      unfold p at e
      omega

end Tri
