import SK474End
import SK257Places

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
open Finset
variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]

theorem trace475 (i : K →+* F) (f : (K →+* ℂ) → ℝ) (g : InfinitePlace K → ℝ)
    (hf : ∀ φ ψ, InfinitePlace.mk φ = InfinitePlace.mk ψ → f φ = f ψ) :
    (∑ v : InfinitePlace F, (Place.inf v).weight *
      (f (v.embedding.comp i) + g (InfinitePlace.mk (v.embedding.comp i)))) =
      (𝔼 φ, f φ) + 𝔼 φ : K →+* ℂ, g (InfinitePlace.mk φ) := by
  let h := fun φ : K →+* ℂ => f φ + g (InfinitePlace.mk φ)
  have hh (φ ψ : K →+* ℂ) (e : ∀ x, ‖φ x‖ = ‖ψ x‖) : h φ = h ψ := by
    have k : InfinitePlace.mk φ = InfinitePlace.mk ψ := InfinitePlace.ext _ _ e
    unfold h
    rw [hf φ ψ k,k]
  have hp := places257 i h hh 0
  simp only [add_zero,h,expect_add_distrib] at hp
  exact hp

variable {X J : Type} {A : Env X} {N : ℕ} [Fintype X] [Fintype J]
    (P : WindowPrice.Mux K A J (Fin 2) N)
    (q : Fin 2 → Fin (N+1) → ℚ) (u : Fin N → ℚ)

def budget475 (b : ℕ) (ε δ : ℝ) (φ : K →+* ℂ) :=
  (b:ℝ) * ((1+ε) * base474 P q u φ + δ) +
    (Fintype.card (Fin 2) : ℝ)*(1+Real.log (Nat.card (P.Assign b)))

theorem pool475 (b : ℕ) (ε δ κ : ℝ) (i : K →+* F) (g : InfinitePlace K → ℝ) :
    (∑ v : InfinitePlace F, (Place.inf v).weight *
      ((κ/b) * budget475 P q u b ε δ (v.embedding.comp i) +
       g (InfinitePlace.mk (v.embedding.comp i)))) =
    (κ/b) * ((b:ℝ) * ((1+ε) * (𝔼 φ, base474 P q u φ) + δ) +
      (Fintype.card (Fin 2) : ℝ)*(1+Real.log (Nat.card (P.Assign b)))) +
      𝔼 φ : K →+* ℂ, g (InfinitePlace.mk φ) := by
  have he := trace475 i (fun φ => (κ/b) * budget475 P q u b ε δ φ) g
    (fun φ ψ e => by rw [budget475,budget475,invariant474 P q u φ ψ e])
  simp only [budget475,expect_add_distrib,Fintype.expect_const,← mul_expect] at he
  exact he

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.trace475
#print axioms Erdos366.Skeleton.Neutral.budget475
#print axioms Erdos366.Skeleton.Neutral.pool475
