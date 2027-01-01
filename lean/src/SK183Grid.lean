import SK183BandFacts
import SK149Delta
import FlagFinite
import FlagIntegral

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
set_option maxHeartbeats 6200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Global366.GainLink.Packet Global366.GainLink Erdos366.Skeleton.ShortRows
open MeasureTheory
variable (D : Mesh)

/-- Refinement also controls endpoint samples. No midpoint convention
is imposed on the original input. -/
theorem refined183 {I : Type} {H : Mesh} {q : Profile I}
    (h : H.Step q) (hr : ∀ i ≤ H.N, ∃ j ≤ D.N, H.z i = D.z j) : D.Step q := by
  refine ⟨D.positive,D.increasing,?_,?_⟩
  · intro g m hm u hu
    have he (i : ℕ) (hi : i ≤ H.N) : H.z i ≤ u ↔ H.z i ≤ D.z m := by
      refine ⟨fun h₁ => ?_,fun h₁ => h₁.trans hu.1⟩
      obtain ⟨j,hj,he⟩ := hr i hi
      rw [he] at h₁ ⊢
      apply D.increasing.monotoneOn hj hm.le
      by_contra! h₂
      exact hu.2.not_ge ((D.increasing.monotoneOn hm hj (Nat.succ_le_of_lt h₂)).trans h₁)
    have hu₀ := bandPos183 D hm.le
    by_cases h₁ : u ∈ Set.Ico (H.z 0) (H.z H.N)
    · obtain ⟨i,hi,hiu⟩ := Component.mesh_cell H h₁
      exact (h.on_cell g i hi u hiu).trans (h.on_cell g i hi _ ⟨(he i hi.le).mp hiu.1,
        lt_of_not_ge (fun hx => hiu.2.not_ge ((he (i+1) hi).mpr hx))⟩).symm
    · rw [h.off_grid g u (hu₀.trans_le hu.1) h₁,h.off_grid g _ hu₀]
      intro hx
      exact h₁ ⟨(he 0 (Nat.zero_le _)).mpr hx.1,
        lt_of_not_ge (fun hy => hx.2.not_ge ((he H.N le_rfl).mp hy))⟩
  · intro g u hu hout
    apply h.off_grid g u hu
    intro hw
    obtain ⟨a,ha,e⟩ := hr 0 (Nat.zero_le _)
    obtain ⟨b,hb,f⟩ := hr H.N le_rfl
    apply hout
    rw [Set.mem_Ico, e, f] at hw
    exact ⟨(D.increasing.monotoneOn (Nat.zero_le _) ha (Nat.zero_le _)).trans hw.1,
      hw.2.trans_le (D.increasing.monotoneOn hb (show D.N ≤ D.N from le_rfl) hb)⟩

/-- Main term of the scalar radius for the actual common mesh. -/
def main183 (i : S) (ρ : ℝ) :=
  (∑ g : Gal(E/ℚ), ∑ m ∈ Finset.range D.N,
    (d.scalar i g ((D.z m + D.z (m+1))/2) : ℝ) *
      (1/D.z m - ρ/D.z (m+1))) / (Module.finrank ℚ E:ℝ)

omit [IsGalois ℚ E] in
theorem meshMass183 (i : S) (hD : partition d D) :
    main183 d D i 1 = delta d (some i) := by
  rw [deltaSingle, main183, Global366.GainLink.Packet.R]
  apply congrArg (· / (Module.finrank ℚ E:ℝ))
  have hs := refined183 D (d.scalarStep i) hD.1
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [(Component.step_integral D (fun u => (d.scalar i g u : ℝ))
    (fun m hm u hu => by rw [hs.on_cell g m hm u hu])
    (fun u hu hout => by simp [hs.off_grid g u hu hout])).2]
  refine Finset.sum_congr rfl fun m hm => ?_
  have h := Finset.mem_range.mp hm
  have hmid := bandMid183 D h
  rw [hs.on_cell g m h _ ⟨hmid.1.le,hmid.2⟩]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.refined183
#print axioms Erdos366.Skeleton.Neutral.main183
#print axioms Erdos366.Skeleton.Neutral.meshMass183
