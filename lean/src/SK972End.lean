import SK971End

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


open Finset Real Sensor Profile Asymptotic ScaledModel ProbeCalculus.World
attribute [local instance] Cone.costs
variable {K D : Type} [Field K] [NumberField K] {v : FinPlace K} [Fintype D]
    {κ : ℝ} {L : ScaledModel v κ} (c : Cut)
    {X : L.ι → Type} [∀ j, Finite (X j)] [∀ j, Nonempty (X j)]
    (A : ∀ j, Env (X j)) (base : Read L.series A)
set_option maxHeartbeats 6000000
set_option maxRecDepth 31000


theorem live972 [WindowLaws L] {J : Type} [Fintype J]
    (l u h w : D → ℝ) (R r₀ a b t : ℝ)
    (hr : 0 < R) (h₀ : 0 < r₀) (ha : 0 ≤ a) (hl : ∀ i, r₀ ≤ l i) (hu : ∀ i, 0 < u i)
    (ht : a + R * Fintype.card D / r₀ ≤ t)
    (x g : D → ∀ j, X j → L.R j) (y : D → J → ∀ j, X j → L.R j)
    (hx : ∀ i, ∀ᶠ j in L.U, (A j).Typed c.I (x i j))
    (hg : ∀ i, ∀ᶠ j in L.U, (A j).Typed c.I (g i j))
    (hy : ∀ i s, ∀ᶠ j in L.U, (A j).Typed c.I (y i s j))
    (d : D → J → ℝ) (hd : ∀ i s, 0 < d i s) (hh : ∀ i s, (h i-t)*u i ≤ d i s)
    (e : D → J → L.I → L.B) (he : ∀ i, ∀ᶠ m in L.u, ∀ s,
      (L.lab m).av (e i s m) ≤ exp (-(d i s/L.b m)))
    (hs : ∀ i, ∀ᶠ j in L.U, ∀ z, x i j z = g i j z + ∑ s, L.red j (e i s j.1) * y i s j z)
    (hgt : ∀ i, Read.tap (up t) (g i) ≤ base)
    (hyt : ∀ i s, Read.tap (up t) (y i s) ≤ base)
    (hw : demand944 c A g (fun i => rise 0 (h i) (Set.Ico (l i) (u i))) ≤ base) :
    demand944 c A x (supplied939 l u h w R r₀ a b) ≤ base := by
  apply Read.le_iff.mpr
  intro W Z H
  have hw' := ((sees944 c A g hg _ W Z).mp (H.mono hw)).2
  refine (sees944 c A x hx _ W Z).mpr ⟨H.assigns,fun i => ?_⟩
  have hk := localSum943 (W:=W) (c:=c) (b:=b) l u h w hr h₀ ha hl ht i (hu i)
    (x:=fun j q => g i j (Z j q)) (H.assigns.typed (hg i))
    (sees_tap.mp (H.mono (hgt i))).2 (hw' i)
    (d i) (hd i) (hh i) (e i) (he i) (fun s j q => y i s j (Z j q))
    (fun s => H.assigns.typed (hy i s)) (fun s => (sees_tap.mp (H.mono (hyt i s))).2)
  refine hk.congr ?_
  filter_upwards [hs i] with j hj
  funext q
  simp only [Pi.add_apply,Finset.sum_apply,hj]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.live972
