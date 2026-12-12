import Tri.Multi

namespace Tri

/-- An open interval between consecutive multiples of p avoids all multiples. -/
private theorem residues_differ {p x y j : Int}
    (hp : 0 < p) (lo : 0 < y-x-p*j) (hi : y-x-p*j < p) :
    x % p ≠ y % p := by
  intro he
  let k := y/p-x/p-j
  have hk : p*k = y-x-p*j := by
    have hx := Int.emod_add_mul_ediv x p
    have hy := Int.emod_add_mul_ediv y p
    unfold k
    rw [Int.mul_sub, Int.mul_sub]
    omega
  by_cases h : k ≤ 0
  · have := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt hp)
    omega
  · have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) (Int.le_of_lt hp)
    omega

/-- The interval start displacements for the two generators are 3q and -2q. -/
private theorem multi_gap {a b m p q u v : Int} (hq : 0 < q) (hp : 7*q ≤ p)
    (ha : m*a = 3*q+p*u) (hb : m*b = -2*q+p*v)
    {d : Int} (hd : Gap a b d) : ∃ j, q ≤ m*d-p*j ∧ m*d-p*j ≤ p-q := by
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨u, by omega⟩
  · exact ⟨v-1, by grind⟩
  · exact ⟨u+v, by grind⟩
  · exact ⟨v-u-1, by grind⟩
  · exact ⟨2*u, by grind⟩
  · exact ⟨2*v-1, by grind⟩
  · exact ⟨2*u+v, by grind⟩
  · exact ⟨u+2*v-1, by grind⟩
  · exact ⟨2*(u+v), by grind⟩

private def block (m p q x : Int) : List Int :=
  (List.range q.toNat).map fun i : Nat => (m*x+i)%p

private theorem block_disjoint {a b m p q u v : Int} (hq : 0 < q) (hp : 7*q ≤ p)
    (ha : m*a = 3*q+p*u) (hb : m*b = -2*q+p*v)
    {x y : Int} (hd : Gap a b (y-x)) {t : Int}
    (hx : t ∈ block m p q x) (hy : t ∈ block m p q y) : False := by
  obtain ⟨i,hi,ei⟩ := List.mem_map.mp hx
  obtain ⟨j,hj,ej⟩ := List.mem_map.mp hy
  obtain ⟨k,lo,up⟩ := multi_gap hq hp ha hb hd
  rw [Int.mul_sub] at lo up
  have := List.mem_range.mp hi
  have := List.mem_range.mp hj
  exact residues_differ (j := k) (by omega) (by omega) (by omega) (ei.trans ej.symm)

/-- A cyclic q-fold coloring with p = 2a+3b and q = floor(p/7). -/
theorem multi_upper {a b : Int} (ha : 0 < a) (hab : a < b) (hp : Primitive a b) :
    Multi a b (2*a+3*b) ((2*a+3*b)/7) := by
  let p := 2*a+3*b
  let q := p/7
  have hq : 0 < q := by unfold q p; omega
  have hpq : 7*q ≤ p := by unfold q; omega
  obtain ⟨u,v,h⟩ := hp
  let m := (3*u-2*v)*q
  have h' := congrArg (fun z => z*q) h
  have hm₁ : m*a = 3*q+p*(-v*q) := by unfold m p; grind
  have hm₂ : m*b = -2*q+p*(u*q) := by unfold m p; grind
  refine ⟨hq, by omega, block m p q, ?_, ?_, ?_, ?_⟩
  · intro x
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ List.pairwise_lt_range
    intro i j hi hj hij
    have := List.mem_range.mp hj
    apply residues_differ (j := 0) <;> omega
  · intro x
    simp only [block, List.length_map, List.length_range]
    omega
  · intro x t ht
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
    exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
  · intro x y e t hx hy
    rcases gap_of_square e with hd|hd
    · exact block_disjoint hq hpq hm₁ hm₂ hd hx hy
    · exact block_disjoint hq hpq hm₁ hm₂ hd hy hx

end Tri
