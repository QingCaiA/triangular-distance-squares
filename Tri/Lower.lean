import Tri.Graph
import Tri.Fresh

namespace Tri

private theorem bound {k : Nat} {l : List Int} (hn : l.Nodup)
    (h : ∀ t ∈ l, 0 ≤ t ∧ t < k) : l.length ≤ k := by
  have sub : l ⊆ (List.range k).map (fun n : Nat => (n : Int)) := by
    intro t ht
    have := h t ht
    exact List.mem_map.mpr ⟨t.toNat, List.mem_range.mpr (by omega), by omega⟩
  simpa using hn.length_le_of_subset sub

private theorem exact_hit {k : Nat} {l : List Int} (hn : l.Nodup)
    (h : ∀ t ∈ l, 0 ≤ t ∧ t < k) (hl : l.length = k)
    (r : Int) (hr : 0 ≤ r ∧ r < k) : (l.map (fun t => if t=r then (1:Int) else 0)).sum = 1 := by
  have hm : r ∈ l := by
    apply Classical.byContradiction
    intro he
    have b := bound (List.nodup_cons.mpr ⟨he,hn⟩) (k := k) (by
      intro t ht
      rcases List.mem_cons.mp ht with rfl|h'
      · exact hr
      · exact h t h')
    rw [List.length_cons] at b
    omega
  have cnt : ∀ L : List Int, (L.map (fun t => if t=r then (1:Int) else 0)).sum =
      (L.count r : Int) := by
    intro L
    induction L with
    | nil => simp
    | cons a L ih =>
      rw [List.map_cons, List.sum_cons, ih, List.count_cons]
      by_cases e : a = r <;> simp [e] <;> omega
  rw [cnt,hn.count, ite_eq_left hm]
  rfl

/-- Offsets of the closed neighbourhood. -/
def ball (a b : Int) : List Int := [0,a,-a,b,-b,a+b,-(a+b)]

private theorem rainbow {a b : Int} {k : Nat} {c : Int → Int}
    (ha : 0 < a) (hab : a < b) (h : Proper a b k c) (x : Int) :
    ((ball a b).map fun t => c (x+t)).Nodup := by
  have nd : (ball a b).Nodup := by
    simp [ball,List.nodup_cons]
    omega
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ nd
  intro s t hs ht hne
  apply h.2
  simp [ball] at hs ht
  change s ≠ t at hne
  refine ⟨by omega, ?_⟩
  by_cases e : s=0
  · left; unfold Edge; omega
  by_cases f : t=0
  · left; unfold Edge; omega
  · right; exact ⟨x, by unfold Edge; omega, by unfold Edge; omega⟩

private theorem ball_range {a b : Int} {k : Nat} {c : Int → Int}
    (h : Proper a b k c) (x : Int) :
    ∀ t ∈ ((ball a b).map fun s => c (x+s)), 0 ≤ t ∧ t < k := by
  intro t ht
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp ht
  exact h.1 _

theorem seven_lower {a b : Int} (ha : 0 < a) (hab : a < b)
    {k : Nat} (h : Can a b k) : 7 ≤ k := by
  obtain ⟨c,hc⟩ := h
  have := bound (rainbow ha hab hc 0) (ball_range hc 0)
  simpa [ball] using this

def Period (c : Int → Int) (d : Int) : Prop := ∀ x, c (x+d) = c x

theorem Period.mul {c : Int → Int} {d : Int} (h : Period c d) (n : Int) :
    Period c (n*d) := by
  have aux : ∀ m : Nat, Period c ((m:Int)*d) := by
    intro m
    induction m with
    | zero => intro x; simp
    | succ m ih =>
      intro x
      rw [Int.natCast_succ, Int.add_mul, Int.one_mul, ← Int.add_assoc, h, ih]
  cases n with
  | ofNat m => exact aux m
  | negSucc m =>
    intro x
    rw [Int.negSucc_eq,Int.neg_mul]
    have e := aux (m+1) (x + -(((m:Int)+1)*d))
    rw [Int.natCast_succ,Int.add_assoc,show -(((m:Int)+1)*d)+((m:Int)+1)*d = 0 by omega,Int.add_zero] at e
    exact e.symm

private theorem ball_period {a b : Int} {c : Int → Int}
    (ha : 0 < a) (hab : a < b) (h : Proper a b 7 c) {d : Int} (hd : d ∈ ball a b) :
    Period c (7*d) := by
  intro x
  let f := fun y => if c y = c x then (1:Int) else 0
  have one : ∀ y, ((ball a b).map fun t => f (y+t)).sum = 1 := by
    intro y
    have e := exact_hit (rainbow ha hab h y) (ball_range h y) rfl (c x) (h.1 x)
    rw [List.map_map] at e
    exact e
  have e := seven_shift (ball a b) rfl f (fun y => by unfold f; split <;> omega)
    one x d 0 hd (by simp [ball])
  simpa [f] using e

theorem seven_period {a b : Int} {c : Int → Int} (ha : 0 < a) (hab : a < b)
    (hp : Primitive a b) (h : Proper a b 7 c) : Period c 7 := by
  obtain ⟨u,v,e⟩ := hp
  have h₁ := (ball_period ha hab h (d := a) (by simp [ball])).mul u
  have h₂ := (ball_period ha hab h (d := b) (by simp [ball])).mul v
  intro x
  rw [show x+7 = x+u*(7*a)+v*(7*b) by grind, h₂, h₁]

def Good (a b : Int) : Prop := ∀ d, Gap a b d → d%7 ≠ 0

theorem seven_iff {a b : Int} (ha : 0 < a) (hab : a < b) (hp : Primitive a b) :
    Can a b 7 ↔ Good a b := by
  constructor
  · rintro ⟨c,h⟩ d hd he
    have e := (seven_period ha hab hp h).mul (d/7) 0
    rw [show d/7*7 = d by omega] at e
    exact h.2 _ _ (square_of_gap ha hab hd 0) e.symm
  · intro hg
    refine ⟨fun x => x%7, proper_of_gap (by intro x; omega) ?_⟩
    intro x d hd
    have h := hg d hd
    omega

/-- The two exceptional primitive pairs (1,3) and (2,3). -/
theorem nine_exact {a : Int} (ha : 0 < a) (hab : a < 3) : Exact a 3 9 := by
  constructor
  · refine ⟨fun x => x%9, proper_of_gap (by intro x; omega) ?_⟩
    intro x d hd
    unfold Gap at hd
    have h : a=1 ∨ a=2 := by omega
    rcases h with rfl|rfl <;> omega
  · rintro n ⟨c,hc⟩
    let L := (List.range 9).map (fun i : Nat => c i)
    have hn : L.Nodup := by
      apply List.pairwise_map.mpr
      apply List.Pairwise.imp_of_mem _ List.pairwise_lt_range
      intro i j hi hj hij
      have hi' := List.mem_range.mp hi
      have hj' := List.mem_range.mp hj
      have g : Gap a 3 ((j:Int)-i) := by
        unfold Gap
        have h : a=1 ∨ a=2 := by omega
        rcases h with rfl|rfl <;> omega
      have h := hc.2 _ _ (square_of_gap ha hab g i)
      rwa [show (i:Int)+(j-i)=j by omega] at h
    have hb := bound hn (k := n) (by
      intro t ht
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
      exact hc.1 _)
    simpa [L] using hb

end Tri
