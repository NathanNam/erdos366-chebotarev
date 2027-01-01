import S14PackDisjoint
import S14PackRaw

namespace Erdos366.Sep
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Set Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Build
open OAI.NumberTheory.ABC.Witt MeasureTheory
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
local notation "p" => v.resPrime.val
open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62 Global366.Jet.L63
open Erdos366.Columns NumberField
attribute [local instance] Erdos366.Columns.library_profiles

open Erdos366.Jets Erdos366.Action Erdos366.Cyclic Erdos366.Rho
variable {E : Type} [Field E] [NumberField E] {l m : ℕ} {b : Set ℝ}
variable (Z : ScaledModel v κ)

variable [IsGalois ℚ E]

/-- Spectral 7425–7435 on a simple base band. The left side uses every
literal jet together. The right side uses the unrestricted frame, and
assesses each slot's full family jointly, including all its orders. -/
theorem packed_split {β : Type*} (w : PPlace E v.resPrime) (B : Frame Z (l+1) m b) (I : Sector) (a : Plane)
    (g : Fontaine.Branch v.resPrime E) (S : Finset ℤ) (T : ℤ → Finset β)
    (o : ℤ → β → ℕ) (f : ℤ → β → ℝ → ℝ) (hi : SimpleBand p b)
    (hc : ∀ᵐ z ∂logHaar, ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (w.val.f:ℤ) ∣ j-i →
      (∀ y ∈ T i, f i y z = 0) ∨ (∀ y ∈ T j, f j y z = 0))
    (hf : ∀ i ∈ S, ∀ j ∈ T i, Window 0 (f i j))
    (hs : ∀ i ∈ S, ∀ j ∈ T i, ∀ᵐ r ∂logHaar, r ∉ b → f i j r = 0)
    (he : ∀ i ∈ S, ∀ j ∈ T i, ∀ᵐ r ∂logHaar, r ∈ b →
      r * f i j r ≤ ceiling v.resPrime (l+1) m) :
    (stack a S fun i => stack a (T i) fun j =>
      literalJet Z I (l+1) m ((slotXi (prism v.resPrime) i g) ^ o i j) a (f i j)).cap a =
    ∑ i ∈ S, (stack a (T i) fun j =>
      ((unshifted Z E (l+1) m I (f i j)).shift a).transfer
        ((action Z E (l+1) m).act ((slotXi (prism v.resPrime) i g) ^ o i j))
        (Probe.tap a)).cap a := by
  obtain ⟨P,hP⟩ := cover_family Z E B I S T f hf hs he
  refine masked_raw (action Z E (l+1) m) a S (fun i => slotXi (prism v.resPrime) i g) T o P
    (fun i j => unshifted Z E (l+1) m I (f i j)) ?_ (overLit Z E (l+1)) _ hP
    (kept Z E B I hi (ceiling_end _ _ _))
  intro i hi'
  let D := ⋂ y ∈ T i, {z | f i y z = 0}
  have hD : MeasurableSet D :=
    (T i).measurableSet_biInter fun y hy =>
      measurableSet_eq_fun (hf i hi' y hy).measurable measurable_const
  have hd (z : ℝ) : z ∈ D ↔ ∀ y ∈ T i, f i y z = 0 := by simp [D]
  have B₁ : Frame Z (l+1) m (b ∩ Dᶜ) :=
    ⟨B.pos,B.more,B.band.subset inter_subset_left (B.band.measurable.inter hD.compl)⟩
  have B₂ : Frame Z (l+1) m (b ∩ D) :=
    ⟨B.pos,B.more,B.band.subset inter_subset_left (B.band.measurable.inter hD)⟩
  have hdis : Disjoint (b ∩ Dᶜ) (b ∩ D) :=
    Set.disjoint_left.mpr fun _ hx hy => hx.2 hy.2
  let h := ceiling_end v.resPrime (l+1) m
  refine ⟨_,_,?_,block_meet_zero Z E B₁ B₂ I h hdis,
    stable_multi Z E _ (stable_one Z I _),?_⟩
  · intro y hy
    apply covered Z E B₁ I (hP i hi' y hy).2 (hf i hi' y hy) _
      ((he i hi' y hy).mono fun _ he' hm => he' hm.1)
    filter_upwards [hs i hi' y hy] with z hz
    intro hn
    by_cases h' : z ∈ D
    · exact (hd z).mp h' y hy
    · exact hz fun hb => hn ⟨hb,h'⟩
  · intro j hj hne
    by_cases heq : (w.val.f:ℤ) ∣ j-i
    · right
      intro y hy
      apply covered Z E B₂ I (hP j hj y hy).2 (hf j hj y hy) _
        ((he j hj y hy).mono fun _ he' hm => he' hm.1)
      filter_upwards [hs j hj y hy,hc] with z hz hz'
      intro hn
      rcases hz' i hi' j hj hne heq with hzero | hzero
      · exact hz fun hb => hn ⟨hb,(hd z).mpr hzero⟩
      · exact hzero y hy
    · left
      rw [← (place_indices g w).1] at heq
      exact (split_shifts g heq).1

end
end Erdos366.Sep
