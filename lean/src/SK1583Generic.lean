import SK1583Many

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


open WindowPrice Erdos366.TwoCuts Erdos366.FixedTaps
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
set_option maxHeartbeats 430000
set_option diagnostics true
set_option maxRecDepth 9800
omit [IsGalois ℚ E]
variable {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ)

theorem generic1583 (p : Plan d G)
    (b : ∀ x : Fin p.A × Alphabet d, Family (p.pkt x.1 x.2).Ω) (e : ℝ)
    (he : ∀ x, extends1503 (p.pkt x.1 x.2).taps (b x) e)
    (P : (Fin p.A × Alphabet d) → Read Z.series (fun _ => (XZ d p).env))
    (hp : ∀ x, (P x).Realizes (fun i =>
      (b x (Z.series.lab i)).comap (fun u : (XZ d p).Ω => u x))) :
    ∃ c z : Family (XZ d p).Ω,
      (Finset.univ.sup P).Realizes (fun i => z (Z.series.lab i)) ∧
      ((XZ d p).background.read Z).Realizes (fun i => c (Z.series.lab i)) ∧
      Covers Z (XZ d p).env c z (∑ _ : Fin p.A × Alphabet d, e) := by
  let Q : Fin p.A × Alphabet d → Family (XZ d p).Ω :=
    fun x m => (b x m).comap (fun y : (XZ d p).Ω => y x)
  obtain ⟨c,u,h⟩ := sumReal1503 (X:=fun x : Fin p.A × Alphabet d => (p.pkt x.1 x.2).Ω)
    (fun x => (p.pkt x.1 x.2).env) (fun x => (p.pkt x.1 x.2).taps) b (fun _ => e)
    (fun x y => y x) (B:=(XZ d p).env) (fun a _ _ _ h₀ => h₀ a) he Finset.univ Z
  refine ⟨c,fun m => ∑ x, Q x m,?_,?_,h⟩
  · exact families1583 Z (A:=(XZ d p).env) P Q hp Finset.univ
  · rw [prior1583 d Z p]
    exact u

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.generic1583
