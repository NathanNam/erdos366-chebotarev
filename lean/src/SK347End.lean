import SK347Rows
import SK344Pair

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Erdos366.Skeleton.ShortRows Global366.GainLink.Packet Global366.GainLink Global366.RealLocal
open Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Read366 Station
variable {M j k : ℕ} (T : Slots E M)
set_option maxHeartbeats 2400000

open Global366.SlotEnergy.Component Global366.SlotEnergy.Component.Splice.Cross
local notation "U[" n "," j "," k "]" => Remaining (Supply T n j) (Move E n j) k

theorem equiv347 {I A : Type} [Fintype I] (f q : I → A → ℝ → ℕ)
    (n b : ℕ) (g : A) (u : ℝ) (p : Equiv.Perm I) (e : ∀ i, q i g u = f (p i) g u) :
    (∑ s, reachedAt b (finalOrders f n g u s)) =
      ∑ s, reachedAt b (finalOrders q n g u s) := by
  simp only [Fintype.sum_sum_type,finalOrders,Sum.elim_inl,Sum.elim_inr,e]
  exact congrArg (_ + ·) (Equiv.sum_comp p (fun l => reachedAt b (f l g u))).symm

omit [IsGalois ℚ E] in
theorem levels347 (he : Even n) (hj : 0 < j) (hk : 0 < k)
    {X : ℝ} (hX : 192 ≤ X) (g : Aut E) (u : {u : ℝ // 0 < u}) {b : ℕ} (hb : 0 < b) :
    let W := fixedBatch T n j
    (∑ p, reachedAt b ((W.sheet hk).sourceOrders X p g u.val)) =
      ∑ s, reachedAt b (finalOrders (fun l : U[n,j,k] => sorted343 T W l X) n g u.val s) := by
  intro W
  let e := Equiv.swap (anchor343 T g) g
  have h := equiv347 (W.scalar k X) (fun l => sorted343 T W l X) n b g u.val
    (perm343 T e n j k) (fun l =>
      recover343 T e (swap344 T g) l X g (Equiv.swap_apply_left _ _) u.val)
  exact (fixed_levels T he hj hk hX g u hb).trans h

theorem basis347 {I J : Type} [Fintype I] [Fintype J] {Z : ℕ} (W : Batch T I J Z)
    {X : ℝ} (p : Presentation x y P (Remaining I J k) L n)
    (hp : p.scalar = fun l => sorted343 T W l X)
    {A : ℤ} {w u : E} (hA : A ≤ -(2^60)) (hz : w^2+w+1=0)
    (hu : FullPoly (A:E) u=0) (ha : x/y = (1-u)/(w-w^2*u))
    (hn : 0 < n) (he : Even n) (hx : Nonrational x y)
    (F : Family E) (hw : Wdata x y F) (hs : SlotStable x y F)
    (D : Mesh) (hD : partition p D) (i : Option (Remaining I J k)) (σ : Gal(E/ℚ))
    (η : ℝ) (hη : 0 < η) :
    ∃ a : ℝ, 0 < a ∧ ∀ δ ∈ Set.Ioo 0 a, ∃ gap : ℕ,
      ∀ᶠ j : ℕ in atTop, ∃ t ∈ Set.Icc j (j+gap), 0 < t ∧
        atBand p F D i σ η (Real.exp δ) t := by
  exact rows347 p T (by rw [hp]; exact fun _ => labelOnly343 T W _ _)
    hA hz hu ha hn he hx F hw hs D hD i σ η hη

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.equiv347
#print axioms Erdos366.Skeleton.Neutral.levels347
#print axioms Erdos366.Skeleton.Neutral.basis347
