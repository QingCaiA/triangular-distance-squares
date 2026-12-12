import Tri.Defect
import Tri.MultiUpper

namespace Tri

private def total (L : List Int) (g : Int → Int) : Int := (L.map g).sum

private theorem tcons (x : Int) (L : List Int) (g : Int → Int) :
    total (x::L) g = g x + total L g := rfl

private theorem tconst (L : List Int) (c : Int) :
    total L (fun _ => c) = (L.length:Int)*c := by
  induction L with
  | nil => simp [total]
  | cons t L ih =>
    rw [tcons,ih,List.length_cons,Int.natCast_succ,Int.add_mul,Int.one_mul,Int.add_comm]

private theorem tadd (L : List Int) (g h : Int → Int) :
    total L (fun t => g t + h t) = total L g + total L h := by
  induction L with
  | nil => simp [total]
  | cons t L ih => rw [tcons,tcons,tcons,ih]; omega

private theorem tsub (L : List Int) (g h : Int → Int) :
    total L (fun t => g t - h t) = total L g - total L h := by
  induction L with
  | nil => simp [total]
  | cons t L ih => rw [tcons,tcons,tcons,ih]; omega

private theorem tsum (L R : List Int) (f : Int → Int → Int) :
    total L (fun x => total R (f x)) = total R (fun t => total L (fun x => f x t)) := by
  induction L with
  | nil => simp [show ∀ g, total [] g = 0 from fun _ => rfl,tconst]
  | cons t L ih =>
    simp only [tcons,ih]
    rw [tadd]

private theorem tbound {L : List Int} {g : Int → Int} {c : Int}
    (h : ∀ t ∈ L, c ≤ g t) : (L.length:Int)*c ≤ total L g := by
  induction L with
  | nil => simp [total]
  | cons t L ih =>
    have e := ih (fun t ht => h t (by simp [ht]))
    have := h t (by simp)
    rw [tcons,List.length_cons,Int.natCast_succ,Int.add_mul,Int.one_mul]
    omega

private theorem tmember {L : List Int} {g : Int → Int}
    (h : ∀ t, 0 ≤ g t) {x : Int} (hx : x ∈ L) : g x ≤ total L g := by
  induction L with
  | nil => simp at hx
  | cons t L ih =>
    rw [tcons]
    rcases List.mem_cons.mp hx with rfl|he
    · have := tbound (L := L) (fun t _ => h t); omega
    · have := ih he; have := h t; omega

private def initial (n : Int) := (List.range n.toNat).map fun i : Nat => (i:Int)

private theorem init_length {n : Int} (hn : 0 ≤ n) :
    ((initial n).length:Int) = n := by simp [initial]; omega

private theorem init_mem {n t : Int} (ht : 0 ≤ t) (hu : t < n) :
    t ∈ initial n := List.mem_map.mpr ⟨t.toNat,List.mem_range.mpr (by omega),by omega⟩

private theorem init_unique (n : Int) : (initial n).Nodup := by
  apply List.pairwise_map.mpr
  exact List.pairwise_lt_range.imp (by intro x y h; omega)

private def bit (L : List Int) (t : Int) : Int := if t ∈ L then 1 else 0

private theorem point (L : List Int) (u : Int) :
    total L (fun t => if t = u then 1 else 0) = (L.count u : Int) := by
  induction L with
  | nil => simp [total]
  | cons x L ih =>
    rw [tcons,ih,List.count_cons]
    by_cases e : x=u <;> simp [e] <;> omega

private theorem mass {p : Int} {L : List Int} (hn : L.Nodup)
    (hs : ∀ t ∈ L, 0 ≤ t ∧ t < p) : total (initial p) (bit L) = L.length := by
  induction L with
  | nil =>
    have e : bit [] = fun _ => 0 := by funext t; simp [bit]
    rw [e,tconst]; simp
  | cons x L ih =>
    obtain ⟨he,hl⟩ := List.nodup_cons.mp hn
    have hx := hs x (by simp)
    have ht := init_mem hx.1 hx.2
    have eq : bit (x::L) = fun t => (if t=x then 1 else 0) + bit L t := by
      funext t
      by_cases h : t=x
      · subst t; simp [bit,he]
      · simp [bit,h]
    rw [eq,tadd,point,(init_unique p).count,ite_eq_left ht,
      ih hl (by intro t h; exact hs t (by simp [h])), List.length_cons]
    omega

/-- Double count the unused labels over one window of centers. -/
theorem multi_lower {a b : Int} (ha : 0 < a) (hab : a < b)
    (hp : Primitive a b) (hn : ¬ Seven a b) {p q : Int} (hm : Multi a b p q) :
    p ≤ (12*a+19*b)*(p-7*q) := by
  obtain ⟨hq,hpq,F,nd,len,ran,dis⟩ := hm
  let f := fun t x => bit (F x) t
  have pk : ∀ t, Packing a b (f t) := by
    intro t
    constructor
    · intro x; unfold f bit; split <;> omega
    · intro x y h u v
      exact dis x y h t (by simpa [f,bit] using u) (by simpa [f,bit] using v)
  let W := 12*a+19*b
  let D := fun t x => 1-hits a b (f t) x
  have col : ∀ t, 1 ≤ total (initial W) (D t) := by
    intro t
    obtain ⟨y,hl,hu,hy⟩ := local_defect ha hab hp hn (pk t) 0
    have ey : y ∈ initial W := init_mem hl (by unfold W; omega)
    have en : ∀ x, 0 ≤ D t x := by
      intro x
      have := hits_le ha hab (pk t) x
      unfold D; omega
    have em := tmember en ey
    exact Int.le_trans (by unfold D; omega) em
  have row : (fun x => total (initial p) (fun t => D t x)) = fun _ => p-7*q := by
    funext x
    change total (initial p) (fun t => 1 - total (ball a b) (fun i => f t (x+i))) = _
    rw [tsub, tconst, init_length (by omega), Int.mul_one,
      tsum _ _ (fun t i => f t (x+i))]
    have h : (fun i => total (initial p) (fun t => f t (x+i))) = fun _ => q := by
      funext i
      exact (mass (nd (x+i)) (ran (x+i))).trans (len _)
    rw [h,tconst]
    rfl
  have k := tbound (L := initial p) (g := fun t => total (initial W) (D t))
    (c := 1) (fun t _ => col t)
  rw [init_length (by omega),Int.mul_one,tsum _ _ D,row,tconst,
    init_length (by unfold W; omega)] at k
  exact k

end Tri
