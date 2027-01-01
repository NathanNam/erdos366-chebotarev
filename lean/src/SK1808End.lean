import SK1806End
import SK1807End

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


open Erdos366.BatchGate Erdos366.Skeleton.Prime
open Erdos366.UniformStep (grain)
open Real
open scoped NumberField
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000

def tower1808 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K], Imaginary K →
    ∃ (H : Type) (_ : Field H) (_ : NumberField H) (_ : Algebra K H)
      (F : Type) (_ : Field F) (_ : NumberField F) (_ : IsGalois ℚ F)
      (_ : H →+* F) (art : ClassGroup (𝓞 K) ≃* Gal(H/K)), trivialImage1806 art

def mass1808 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsGalois ℚ F], Imaginary F →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ a b : ℝ, 0 < a → a ≤ b → ∀ᶠ G : ℕ in atTop, ∀ u : ℝ,
        (u ∈ Set.Icc (a * (log G)^8) (b * (log G)^8) ∨
          u ∈ Set.Icc (a * (G:ℝ)^6) (b * (G:ℝ)^6)) →
        |(∑ p ∈ selected1807 F G u, log (p:ℝ)) -
          exp u * (exp (grain G) - 1) / Module.finrank ℚ F| ≤ C * (exp u * exp (-c * √u))

theorem intervals1808 (fields : tower1808) (estimate : mass1808) : PrincipalIntervals := by
  intro K _ _ _ him P _ p₀ aux a b ha hab
  obtain ⟨H,_,_,_,F,_,_,_,j,art,identity⟩ := fields K him
  let i := j.comp (algebraMap K H)
  have imag : Imaginary F := fun φ h => him (φ.comp i) (ComplexEmbedding.IsReal.comp i h)
  obtain ⟨c,C,hc,hC,est⟩ := estimate F imag
  have hd : 0 < (Module.finrank ℚ F:ℝ) := by exact_mod_cast Module.finrank_pos
  filter_upwards [avoid1807 aux a ha,est a b ha hab,
    margin1805 a c C _ ha hc hC (inv_pos.mpr hd)] with G avoid bound pos
  intro u hu
  have low := hu.imp (fun h => h.1) (fun h => h.1)
  have gap := pos u low
  rw [inv_mul_eq_div] at gap
  have hp : 0 < ∑ p ∈ selected1807 F G u, log (p:ℝ) := by
    have h := (abs_le.mp (bound u hu)).1
    linarith only [h,gap]
  obtain ⟨p,prime,split,lo,hi⟩ := extract1807 u hp
  obtain ⟨ground,pid⟩ := transfer1806 j art identity split
  obtain ⟨avoidP,avoidAux⟩ := avoid u low p lo.le
  exact ⟨p,prime,avoidP,avoidAux,ground,pid,lo.le,hi⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.tower1808
#print axioms Erdos366.Skeleton.Neutral.mass1808
#print axioms Erdos366.Skeleton.Neutral.intervals1808
