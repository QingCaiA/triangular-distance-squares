import Std

namespace Tri

/-! The seventh power of a finite sum of translations, modulo seven.
The summands may repeat and the underlying function is integer-valued. -/

private def trSum (B : List Int) (f : Int → Int) (x : Int) : Int :=
  (B.map fun b => f (x+b)).sum

private noncomputable def trPow (B : List Int) (f : Int → Int) : Nat → Int → Int
  | 0 => f
  | n+1 => trPow B (trSum B f) n

private theorem tr_cons (a : Int) (B : List Int) (f : Int → Int) (x : Int) :
    trSum (a :: B) f x = f (x+a) + trSum B f x := by
  simp [trSum]

private theorem tr_add (B : List Int) (f g : Int → Int) :
    trSum B (fun x => f x + g x) = fun x => trSum B f x + trSum B g x := by
  funext x
  induction B with
  | nil => simp [trSum]
  | cons b B ih =>
    simp only [tr_cons, ih]
    omega

private theorem tr_shift (B : List Int) (f : Int → Int) (a : Int) :
    trSum B (fun x => f (x+a)) = fun x => trSum B f (x+a) := by
  funext x
  induction B with
  | nil => simp [trSum]
  | cons b B ih =>
    simp only [tr_cons, ih]
    rw [show x + b + a = x + a + b by omega]

private theorem trPow_add (B : List Int) (f g : Int → Int) (n : Nat) (x : Int) :
    trPow B (fun y => f y + g y) n x = trPow B f n x + trPow B g n x := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => rw [trPow, tr_add, ih, trPow, trPow]

private theorem trPow_shift (B : List Int) (f : Int → Int) (n : Nat) (x a : Int) :
    trPow B (fun y => f (y+a)) n x = trPow B f n (x+a) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => rw [trPow, tr_shift, ih, trPow]

private theorem trPow_split (B : List Int) (f : Int → Int) (n : Nat) (x a : Int) :
    trPow (a :: B) f (n+1) x =
      trPow (a :: B) f n (x+a) + trPow (a :: B) (trSum B f) n x := by
  have h : trSum (a :: B) f = fun t => f (t+a) + trSum B f t := funext (tr_cons a B f)
  rw [trPow, h, trPow_add, trPow_shift]

private theorem trPow_zero (B : List Int) (f : Int → Int) (x : Int) :
    trPow B f 0 x = f x := rfl

set_option maxHeartbeats 1500000 in
private theorem trPow_seven_cons (B : List Int) (f : Int → Int) (x a : Int) :
    trPow (a :: B) f 7 x % 7 = (f (x+7*a) + trPow B f 7 x) % 7 := by
  rw [show x + 7 * a = x+a+a+a+a+a+a+a by omega]
  simp only [trPow_split, trPow_zero]
  simp only [trPow]
  omega

private theorem trPow_seven (B : List Int) (f : Int → Int) (x : Int) :
    trPow B f 7 x % 7 = (B.map fun a => f (x+7*a)).sum % 7 := by
  induction B with
  | nil => simp [trPow, trSum]
  | cons a B ih =>
    rw [trPow_seven_cons, List.map_cons, List.sum_cons]
    omega

private theorem tr_const (B : List Int) (c : Int) :
    trSum B (fun _ => c) = fun _ => (B.length : Int) * c := by
  funext x
  induction B with
  | nil => simp [trSum]
  | cons a B ih =>
    rw [tr_cons, ih, List.length_cons, Int.natCast_add, Int.natCast_one, Int.add_mul,
      Int.one_mul, Int.add_comm]

private theorem sum_range (B : List Int) (g : Int → Int) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1) :
    0 ≤ (B.map g).sum ∧ (B.map g).sum ≤ B.length := by
  induction B with
  | nil => simp
  | cons a B ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons]
    have := hg a
    omega

private theorem sum_member (B : List Int) (g : Int → Int) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (a : Int) (ha : a ∈ B) :
    g a ≤ (B.map g).sum ∧ (B.map g).sum + 1 ≤ B.length + g a := by
  induction B with
  | nil => simp at ha
  | cons b B ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons]
    rcases List.mem_cons.mp ha with h | h
    · subst b
      have := sum_range B g hg
      omega
    · have := hg b
      have := ih h
      omega

/-- A length-seven exact translational cover forces all seven dilated samples to agree. -/
theorem seven_shift (B : List Int) (hlen : B.length = 7) (f : Int → Int)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hone : ∀ x, (B.map fun b => f (x+b)).sum = 1)
    (x : Int) (a b : Int) (ha : a ∈ B) (hb : b ∈ B) :
    f (x+7*a) = f (x+7*b) := by
  have ht : trSum B f = fun _ => 1 := funext hone
  have hm := trPow_seven B f x
  simp only [trPow, ht, tr_const, hlen] at hm
  have h1 := sum_member B (fun c => f (x+7*c)) (fun c => hf _) a ha
  have h2 := sum_member B (fun c => f (x+7*c)) (fun c => hf _) b hb
  have ha' := hf (x+7*a)
  have hb' := hf (x+7*b)
  omega

/- Each application reads points at distance at most s, so n iterations
only depend on the input function on the interval of radius n*s. -/
private theorem trPow_local (B : List Int) (s : Int) (_hs : 0 < s)
    (hbnd : ∀ b ∈ B, -s ≤ b ∧ b ≤ s) (x : Int) (n : Nat) (f g : Int → Int)
    (hfg : ∀ y, x - (n : Int)*s ≤ y → y ≤ x + (n : Int)*s → f y = g y) :
    trPow B f n x = trPow B g n x := by
  induction n generalizing f g with
  | zero => exact hfg x (by simp) (by simp)
  | succ n ih =>
    rw [trPow, trPow]
    apply ih
    intro y h1 h2
    unfold trSum
    apply congrArg List.sum
    apply List.map_congr_left
    intro b hb
    have := hbnd b hb
    have hm : ((n+1 : Nat) : Int)*s = (n : Int)*s + s := by
      rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
    rw [hm] at hfg
    exact hfg (y+b) (by omega) (by omega)

/-- For steps of size at most s the exact-cover hypothesis is needed only
at centers in the interval [x - 6*s, x + 6*s]. -/
theorem local_seven_shift (B : List Int) (hlen : B.length = 7) (s : Int) (hs : 0 < s)
    (hbnd : ∀ b ∈ B, -s ≤ b ∧ b ≤ s) (f : Int → Int)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (x : Int)
    (hone : ∀ y, x-6*s ≤ y → y ≤ x+6*s → (B.map fun b => f (y+b)).sum = 1)
    (a b : Int) (ha : a ∈ B) (hb : b ∈ B) : f (x+7*a) = f (x+7*b) := by
  have hpow : trPow B f 7 x = 7^6 := by
    change trPow B (trSum B f) 6 x = _
    rw [trPow_local B s hs hbnd x 6 (trSum B f) (fun _ => 1) hone]
    simp only [trPow, tr_const, hlen]
    decide
  have hm := trPow_seven B f x
  rw [hpow] at hm
  have h1 := sum_member B (fun c => f (x+7*c)) (fun c => hf _) a ha
  have h2 := sum_member B (fun c => f (x+7*c)) (fun c => hf _) b hb
  have ha' := hf (x+7*a)
  have hb' := hf (x+7*b)
  omega

end Tri
