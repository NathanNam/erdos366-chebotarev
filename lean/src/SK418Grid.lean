import SK417End
import SK405End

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


open Erdos366.Prices.Cut Gauss PowerPrice Asymptotic
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
variable {K X J : Type} [Field K] {A : Env X} {N : ℕ}
  (P : WindowPrice.Mux K A J (Fin 2) N)
  {F B : Type} [Field F] [Field B]
local notation "ν[" a "]" => Var (P.Assign a) P.Term
set_option maxHeartbeats 11000000
set_option maxRecDepth 14000

def grid418 (κ M : ℝ) (C : Fin 2 → ℝ) (R₀ : Fin 2 → Fin (N+1) → ℝ) (T : Fin N → ℝ)
    (H b α ε : ℝ) : Option ν[b] → ℝ :=
  pad (modeW291 P b true (sensorW210 P H b α ε)) +
    fun o : Option ν[b] => (κ/b) * o.elim (-M) (shift384 P b C R₀ T)

theorem zero418 (κ M : ℝ) (C : Fin 2 → ℝ) (R₀ : Fin 2 → Fin (N+1) → ℝ) (T : Fin N → ℝ)
    (H b α ε : ℝ) :
    ∀ o ∈ unitSet302 (noise298 P b), grid418 P κ M C R₀ T H b α ε o = 0 := by
  intro o ho
  obtain ⟨j,hj,rfl⟩ := mem302 ho
  change modeW291 P b true (sensorW210 P H b α ε) j + κ/b * shift384 P b C R₀ T j = 0
  rw [quiet298 P H b α ε j hj,noise384 P b C R₀ T j hj,mul_zero,add_zero]

theorem radius418 (κ M : ℝ) (C : Fin 2 → ℝ) (R₀ : Fin 2 → Fin (N+1) → ℝ) (T : Fin N → ℝ) :
    ∀ᶠ H : ℝ in atTop, ∀ b : ℝ, 0 < b → ∀ α ε : ℝ,
    ∀ (R : Rig F (P.Assign b) P.Term) (n : ℕ) (d : F) (V : P.Assign b → Data382 (aux342 P b F) N),
    (∀ x, fixed417 P b d (V x)) →
    ∀ (a : Arena F B) (p : PriceAt B), a.Generic p → p.av (a.emb d) ≤ Real.exp (1/b) →
    ∀ i x, p.av (y404 (unitSet302 (noise298 P b)) (output417 P b R n V)
        a (grid418 P κ M C R₀ T H b α ε) i x) ≤ 1 := by
  filter_upwards [reserve413 (F:=F) (B:=B) P κ M 1 C R₀ T] with H h
  intro b hb α ε R n d V hV a p hp hd i x
  let w := grid418 P κ M C R₀ T H b α ε
  have hz := hp.av_x w
  have he := h b hb α ε p.av a.emb (a.x w) hz
  have hn := noise398 P H b α ε κ M C R₀ T p.av (a.x w) hz
  have hq : 1 ≤ Real.exp (1/b) := Real.one_le_exp_iff.mpr (by positivity)
  exact pair417 P b R n d V hV p.av p.ultra a.emb (a.x w) hq hd hn he i x

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.grid418
#print axioms Erdos366.Skeleton.Neutral.zero418
#print axioms Erdos366.Skeleton.Neutral.radius418
