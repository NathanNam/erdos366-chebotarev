import SK1120End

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


open Real PowerPrice Erdos366.Noise
set_option maxHeartbeats 1800000
set_option maxRecDepth 49000
variable {Λ F J : Type} [Field F] {I D : Λ → Type}
    [∀ a, Fintype (D a)] [∀ a, DecidableEq (D a)] {N : Λ → ℕ} {n : ℕ}
    (W : ∀ a, Plan692 (I a) (D a) (N a))
    (l : ∀ a, ℕ → D a → ℝ) (α : ℝ) (b : ℕ) (s : J → ℝ) (M : ℝ)
local notation "ν₀" => Layout1106 D N J n

def rotate1128 {ν : Type} (τ : F →+* ℂ) (χ : ν → F) (z : Option ν → ℂ) (o : Option ν) :=
  τ (lift209 χ o) * z o

theorem radius1128 {ν : Type} (τ : F →+* ℂ) {χ : ν → F} (hc : phases209 χ)
    (z : Option ν → ℂ) (o : Option ν) :
    ‖rotate1128 τ χ z o‖ = ‖z o‖ := by
  have hu : ‖τ (lift209 χ o)‖ = 1 := by
    obtain ⟨m,hm,he⟩ := phasesLift209 hc o
    apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm.ne').mp
    rw [← norm_pow,← map_pow,he,map_one,norm_one]
  rw [rotate1128,norm_mul,hu,one_mul]

def payment1128 : Mark1106 D n → ℝ :=
  fee1106 (fun e => l e.1 0 e.2) α b

theorem split1128 (τ : F →+* ℂ) {χ : ν₀ → F} (hc : phases209 χ) (z : Option ν₀ → ℂ)
    (hz : ∀ o, ‖z o‖ = exp (o.elim (-M) (fun j => change1076 W s j - b*fee1076 (payment1128 l α b) j))) :
    let q := rotate1128 τ χ z
    ‖q none‖ = exp (-M) ∧
    (∀ a, q ∘ some ∘ place1076 a ∘ align1074 (W a) ∈ disk (W a).ρ) ∧
    (∀ a (i : D a) (j : Fin (n+1)), ‖q (some (marker1117 N n a i j))‖ =
      exp (-(b:ℝ) * pen (l a 0 i * exp (-2*α)) b j.val)) ∧
    ∀ j : J, ‖q (some (aux1106 N j))‖ = exp (s j) := by
  intro q
  have he (o) := (radius1128 τ hc z o).trans (hz o)
  obtain ⟨ht,hd⟩ := disk1076 W b M s (payment1128 l α b) q he
  refine ⟨ht,hd,?_,?_⟩
  · intro a i j
    unfold q
    rw [he]
    change exp (0 - (b:ℝ) * pen (l a 0 i * exp (-2*α)) b j.val) = _
    rw [zero_sub,neg_mul (b:ℝ)]
  intro j
  unfold q
  rw [he]
  change exp (s j - (b:ℝ)*0) = _
  rw [mul_zero,sub_zero]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.rotate1128
#print axioms Erdos366.Skeleton.Neutral.radius1128
#print axioms Erdos366.Skeleton.Neutral.payment1128
#print axioms Erdos366.Skeleton.Neutral.split1128
