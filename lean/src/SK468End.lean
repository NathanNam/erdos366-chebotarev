import SK464End
import SK226Raw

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


open scoped BigOperators
open PowerPrice Finset WindowPrice
variable {F : Type} [Field F] {K X J : Type} [Field K] {A : Env X} {N : ℕ}
    (P : WindowPrice.Mux K A J (Fin 2) N) (b : ℝ)
    (τ : F →+* ℂ) (ι : K →+* F) (W : Frame442 F N)
    [Fintype X] [Nonempty X] [Fintype J]

theorem forget468 {U V : Type} [Fintype U] [Finite V] [Nonempty V] (g : U → ℝ) :
    letI := Fintype.ofFinite (U × V)
    (𝔼 x : U × V, g x.1) = 𝔼 i, g i := by
  exact @split226 (U × V) U V (Fintype.ofFinite _) _ (Fintype.ofFinite _) _
    (Equiv.refl (U × V)) g

def labels468 (u : J → X) : ℝ :=
  ((‖τ (W.r (Fin.last N))‖⁻¹)^2 + (‖τ (W.s (Fin.last N))‖⁻¹)^2)/2 +
  ∑ j : Fin N, entry464 (τ (ι ((P.win 0).x (u (P.page 0 j)) : K)))
    (τ (ι ((P.win 1).x (u (P.page 1 j)) : K))) (τ (ratio442 W.r W.t j))
    (τ (ratio442 W.s W.t j)) (τ (W.c j))

def mean468 : ℝ := 𝔼 u, labels468 P τ ι W u

omit [Nonempty X] in
theorem remove468 :
    letI := Fintype.ofFinite (P.Assign b)
    (𝔼 x, bound464 P b τ ι W x) = mean468 P τ ι W :=
  forget468 (V:=P.Noise → Seed b) (labels468 P τ ι W)

omit [Nonempty X] in
theorem unchanged468 (b' : ℝ) :
    letI := Fintype.ofFinite (P.Assign b)
    letI := Fintype.ofFinite (P.Assign b')
    (𝔼 x, bound464 P b τ ι W x) = 𝔼 x, bound464 P b' τ ι W x :=
  (remove468 P b τ ι W).trans (remove468 P b' τ ι W).symm

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.forget468
#print axioms Erdos366.Skeleton.Neutral.labels468
#print axioms Erdos366.Skeleton.Neutral.mean468
#print axioms Erdos366.Skeleton.Neutral.remove468
#print axioms Erdos366.Skeleton.Neutral.unchanged468
