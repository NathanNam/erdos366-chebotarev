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


theorem noise973 [WindowLaws L]
    (l u h : D → ℝ) {t : ℝ} (ht : 0 ≤ t) (hl : ∀ i, 0 < l i) (hh : ∀ i, t ≤ h i)
    (f n g : D → ∀ j, X j → L.R j)
    (hf : ∀ i, ∀ᶠ j in L.U, (A j).Typed c.I (f i j))
    (hn : ∀ i, ∀ᶠ j in L.U, (A j).Typed c.I (n i j))
    (he : ∀ i, ∀ᶠ j in L.U, ∀ z, g i j z = f i j z + n i j z)
    (hft : ∀ i, Read.tap (up t) (f i) ≤ base)
    (hnt : ∀ i, Read.tap (up (h i)) (n i) ≤ base)
    (hw : demand944 c A f (fun i => rise 0 (h i) (Set.Ico (l i) (u i))) ≤ base) :
    (∀ i, ∀ᶠ j in L.U, (A j).Typed c.I (g i j)) ∧
    (∀ i, Read.tap (up t) (g i) ≤ base) ∧
    demand944 c A g (fun i => rise 0 (h i) (Set.Ico (l i) (u i))) ≤ base := by
  have hg (i) : ∀ᶠ j in L.U, (A j).Typed c.I (g i j) := by
    filter_upwards [he i,hf i,hn i] with j e p q
    intro x y hxy
    rw [e,e,p hxy,q hxy]
  refine ⟨hg,?_,?_⟩
  · intro i
    apply Read.le_iff.mpr
    intro W Z H
    have hu := (sees_tap.mp (H.mono (hft i))).2
    have hv := (sees_tap.mp (H.mono (hnt i))).2
    refine sees_tap.mpr ⟨H.assigns,(hu.add (hv.cool (by simp [hh i]))).congr ?_⟩
    filter_upwards [he i] with j e
    funext q
    simp only [Pi.add_apply,e]
  have hn' : demand944 c A n (fun i => rise 0 (h i) (Set.Ico (l i) (u i))) ≤ base := by
    refine taps971 c A base n hn _ h ?_ (fun i => ht.trans (hh i)) ?_ hnt
    · intro i
      apply radial_rise _ _ measurableSet_Ico
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (hl i))] with r e
      exact fun hv => e.not_ge hv.1
    intro i r _
    unfold rise
    split
    · exact max_le (ht.trans (hh i)) le_rfl
    exact ht.trans (hh i)
  apply Read.le_iff.mpr
  intro W Z H
  have hs := ((sees944 c A f hf _ W Z).mp (H.mono hw)).2
  have hN := ((sees944 c A n hn _ W Z).mp (H.mono hn')).2
  refine (sees944 c A g hg _ W Z).mpr ⟨H.assigns,fun i => ((hs i).add (hN i)).congr ?_⟩
  filter_upwards [he i] with j e
  funext q
  simp only [Pi.add_apply,e]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.noise973
