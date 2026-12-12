import Tri.Orbit
import Tri.Exact

namespace Tri

/-- The indicator of an independent set in the square. -/
def Packing (a b : Int) (f : Int → Int) : Prop :=
  (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
  (∀ x y, Square a b x y → f x = 1 → f y = 1 → False)

def hits (a b : Int) (f : Int → Int) (x : Int) : Int :=
  ((ball a b).map fun t => f (x+t)).sum

private theorem sum_zero {L : List Int} {f : Int → Int} (h : ∀ i ∈ L, f i = 0) :
    (L.map f).sum = 0 := by
  induction L with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons, List.sum_cons, h i (by simp), ih (by
      intro j hj; exact h j (by simp [hj]))]
    rfl

private theorem count_le {L : List Int} {f : Int → Int} (hn : L.Nodup)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1)
    (hi : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → f i = 1 → f j = 1 → False) :
    (L.map f).sum ≤ 1 := by
  induction L with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.sum_cons]
    obtain ⟨e,g⟩ := List.nodup_cons.mp hn
    by_cases u : f i = 1
    · have he : ∀ j ∈ l, f j = 0 := by
        intro j hj
        have hn' : i ≠ j := by intro h; exact e (h.symm ▸ hj)
        have h : f j ≠ 1 := hi i (by simp) j (by simp [hj]) hn' u
        have := hf j
        omega
      rw [sum_zero he]; omega
    · have := ih g (by
        intro r hr s hs
        exact hi _ (by simp [hr]) _ (by simp [hs]))
      have := hf i
      omega

theorem hits_le {a b : Int} (ha : 0 < a) (hab : a < b)
    {f : Int → Int} (h : Packing a b f) (x : Int) : hits a b f x ≤ 1 := by
  apply count_le (by simp [ball,List.nodup_cons]; omega) (fun i => h.1 _)
  intro s hs t ht ne
  apply h.2
  simp [ball] at hs ht
  refine ⟨by omega, ?_⟩
  by_cases e : s=0
  · left; unfold Edge; omega
  by_cases e' : t=0
  · left; unfold Edge; omega
  · right; exact ⟨x, by unfold Edge; omega, by unfold Edge; omega⟩

private theorem bounds {a b : Int} (ha : 0 < a) (hab : a < b) :
    ∀ t ∈ ball a b, -(a+b) ≤ t ∧ t ≤ a+b := by
  intro t ht; simp [ball] at ht; omega

/-- A full interval of covered centers would force a collision within its middle. -/
theorem local_defect {a b : Int} (ha : 0 < a) (hab : a < b)
    (hp : Primitive a b) (hn : ¬ Seven a b) {f : Int → Int} (h : Packing a b f)
    (l : Int) : ∃ y, l ≤ y ∧ y < l + (12*a+19*b) ∧ hits a b f y = 0 := by
  apply Classical.byContradiction
  intro fail
  let s := a+b
  let w := l+6*s
  let g := fun x => f (w+x)
  have hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1 := fun _ => h.1 _
  have full : ∀ y, -6*s ≤ y → y < 7*b+6*s → hits a b g y = 1 := by
    intro y hy hy'
    have e : hits a b g y = hits a b f (w+y) := by
      simp only [hits,g,Int.add_assoc]
    rw [e]
    have nz : hits a b f (w+y) ≠ 0 :=
      fun hu => fail ⟨w+y,by unfold w s at *; omega,by unfold w s at *; omega, hu⟩
    have le := hits_le ha hab h (w+y)
    have nn : 0 ≤ hits a b f (w+y) := by
      have hsum : ∀ L : List Int, 0 ≤ (L.map fun t => f (w+y+t)).sum := by
        intro L
        induction L with
        | nil => simp
        | cons t L ih =>
          rw [List.map_cons, List.sum_cons]
          have := h.1 (w+y+t)
          omega
      exact hsum _
    omega
  have hs : 0 < s := by unfold s; omega
  have step : ∀ x, 0 ≤ x → x < 7*b → g (x+7*a)=g x ∧ g (x+7*b)=g x := by
    intro x hx hx'
    have shift := local_seven_shift (ball a b) rfl s hs (bounds ha hab) g hg x
      (fun y hy hy' => full y (by omega) (by omega))
    exact ⟨by simpa using shift a 0 (by simp [ball]) (by simp [ball]),
           by simpa using shift b 0 (by simp [ball]) (by simp [ball])⟩
  have occupied : ∃ t ∈ ball a b, g (s+t) = 1 := by
    apply Classical.byContradiction
    intro no
    have z : ∀ t ∈ ball a b, g (s+t) = 0 := by
      intro t ht
      have u : g (s+t) ≠ 1 := fun e => no ⟨t,ht,e⟩
      have := hg (s+t)
      omega
    have ze : hits a b g s = 0 := sum_zero (f := fun t => g (s+t)) z
    have := full s (by omega) (by omega)
    omega
  obtain ⟨t,ht,he⟩ := occupied
  have ht' := bounds ha hab t ht
  apply hn
  apply (good_iff a b).mp
  intro d hd hd'
  have dlo := gap_pos ha hab hd
  have dup : d ≤ 2*s := by unfold Gap at hd; unfold s; omega
  have eq := window_period ha hab hp g step (s+t) (s+t+d)
    (by unfold s at *; omega) (by unfold s at *; omega)
    (by unfold s at *; omega) (by unfold s at *; omega) (by omega)
  have he' : g (s+t+d) = 1 := eq.symm.trans he
  exact h.2 _ _ (square_of_gap ha hab hd (w+(s+t))) he
    (by rw [Int.add_assoc w]; exact he')

end Tri
