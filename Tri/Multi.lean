import Tri.Graph

namespace Tri

/-- Each integer gets q distinct labels from [0,p), disjoint across square edges. -/
def Multi (a b p q : Int) : Prop :=
  0 < q ∧ q ≤ p ∧ ∃ F : Int → List Int,
    (∀ x, (F x).Nodup) ∧ (∀ x, ((F x).length : Int) = q) ∧
    (∀ x t, t ∈ F x → 0 ≤ t ∧ t < p) ∧
    (∀ x y, Square a b x y → ∀ t, t ∈ F x → t ∈ F y → False)

end Tri
