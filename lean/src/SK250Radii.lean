import SK250Markers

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


open PowerPrice Erdos366.Hermite
variable {K X J D : Type} [Field K] {A : Env X} {N : ℕ}
  [Fintype X] [Nonempty X] [Fintype J] [Fintype D]
  (P : WindowPrice.Mux K A J D N)
local notation "ν[" a "]" => Var (P.Assign a) P.Term
set_option maxHeartbeats 7200000
variable {F : Type} [Field F]

omit [Fintype X] [Nonempty X] [Fintype J] [Fintype D] in
theorem radii250 (b α : ℝ) (χ : ν[b] → F) (hχ : phases209 χ)
    (τ : F →+* ℂ) (z : Option ν[b] → ℂ) (s : ν[b] → ℝ) (M : ℝ)
    (hs : ∀ i k, s (.inr (i,k)) = 0)
    (hz : ∀ o, ‖z o‖ = Real.exp (o.elim (-M) (fun l => s l - b*sensorF210 P b α l))) :
    ∀ (i : D) (k : Fin (Nat.card (P.Assign b))),
    ‖τ (lift209 χ (some (.inr (i,k)))) * z (some (.inr (i,k)))‖ =
      Real.exp (-b * pen (P.weight i * Real.exp (-2*α)) b k.val) := by
  intro i k
  have hχ' : ‖τ (χ (.inr (i,k)))‖ = 1 := by
    obtain ⟨n,hn,he⟩ := hχ (.inr (i,k))
    apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').mp
    rw [← norm_pow,← map_pow,he,map_one,norm_one]
  rw [norm_mul,hz]
  simp [lift209,hχ',hs,sensorF210,PowerPrice.extend,charges]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.radii250
