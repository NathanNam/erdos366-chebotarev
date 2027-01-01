import AC21End

namespace Erdos366.Prefix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Set MeasureTheory Filter
open OAI.NumberTheory.Beal.Profile Erdos366.Sep
open scoped Classical
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer Erdos366.FiniteImage Erdos366.FrameCost
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Erdos366.Columns Erdos366.Action Erdos366.Cyclic
open Erdos366.Drop OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Jets.Build OAI.NumberTheory.ABC.Witt
open Erdos366.Jets Erdos366.Flag Erdos366.Diagonal Erdos366.Rho Erdos366.Bands Erdos366.Aligned
open Erdos366.Cells
attribute [local instance] Erdos366.Columns.library_profiles
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    (Z : ScaledModel v κ) (I : Sector)
    {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {β : Type}
    (A : Family v.resPrime β) (e : E →+* ℂ_[v.resPrime])
    (g : β → E ≃ₐ[ℚ] E) (q : β → ℕ)
    (L d P : ℕ) (b : ℝ) (U : List β) (H : ℝ)
local notation "p" => v.resPrime.val

open Erdos366.Scalar

variable {δ α : Type} [Finite α] (ls : List δ) (pos : δ → α)
  (profiles : δ → Family v.resPrime β) (gal : δ → β → E ≃ₐ[ℚ] E)
  (ord : δ → β → ℕ) (slots : δ → List β)

def read_coord (R : Type) [CommRing R] (j : α) : (α → R) →+ R where
  toFun x := x j
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Every visit reads the jet of the indicated coordinate, with that
visit's own bands, automorphisms, orders and list of active labels. -/
def joined :=
  ls.foldr (fun i R => R ⊔
    (jet Z I (profiles i) e (gal i) (ord i) L d b (slots i) H).pull (OAI.NumberTheory.Beal.Cone.up b)
      (fun _ => read_coord (ModO E (p^L)) (pos i))) (Probe.tap (OAI.NumberTheory.Beal.Cone.up b))

theorem jets_fitted (hκ : 0 < κ) (hH : 0 ≤ H)
    (hf : ∀ i ∈ ls, FitsAt (profiles i) (ord i) H L d) :
    let J := joined Z I e L d b H ls pos profiles gal ord slots
    J ≤ Probe.tap (OAI.NumberTheory.Beal.Cone.up (b+H)) ∧
    J.pull (OAI.NumberTheory.Beal.Cone.up b) (times (fun _ => α → ModO E (p^L)) P) ≤ J := by
  intro J
  constructor
  · have hh : ∀ z ∈ I, temp z (OAI.NumberTheory.Beal.Cone.up b) ≤ temp z (OAI.NumberTheory.Beal.Cone.up (b+H)) := by simp [hH]
    unfold J
    unfold joined
    clear J hf
    induction ls with
    | nil => exact Probe.tap_mono hh
    | cons j ls ih =>
      rw [List.foldr_cons]
      exact sup_le ih ((Probe.pull_mono _ (Scalar.upper Z I (profiles j) e (gal j) (ord j)
        L d b (slots j) H hκ hH)).trans (below _ hh))
  · exact stable_join (OAI.NumberTheory.Beal.Cone.up b) P
      (fun i => jet Z I (profiles i) e (gal i) (ord i) L d b (slots i) H)
      (fun i _ => read_coord (ModO E (p^L)) (pos i)) ls
      (fun i hi => stable_nat Z I (profiles i) e (gal i) (ord i) L d P b (slots i)
        H hκ hH (hf i hi))

end
end Erdos366.Prefix
