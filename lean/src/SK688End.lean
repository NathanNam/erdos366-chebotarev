import SK676End
import SK396End
import SK399End
import SK675End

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


open Erdos366.Sim
variable {I D : Type} [Fintype D] [DecidableEq D]
    {bs : List (Erdos366.Chain.Link I D)} {e : D → I}
set_option maxHeartbeats 4200000
set_option maxRecDepth 17000

open Gauss PowerPrice WindowPrice Erdos366.Chain
variable {F : Type} [Field F] {K X J : Type} [Field K] {A : Env X}
    (P : WindowPrice.Mux K A J D bs.length) (b : ℝ)
    (R : Rig F (P.Assign b) P.Term)
    (hb : Function.Bijective (Erdos366.Affine.label bs e))
local notation "U₀" => noise298 P b
local notation "f₀" => ins331 (F:=F) U₀
local notation "V₀" => aux342 P b F
local notation "D₀" => (MvPolynomial.X (Sum.inl none) : V₀)

open Erdos366.Prices.Cut
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
variable (L : PriceModel) (σ : F →+* L.K)
local notation "ν[" k "]" => Var (P.Assign k) P.Term
set_option maxHeartbeats 6400000

theorem pulses688 (κ M : ℝ) (C : D → ℝ)
    (R₀ : D → Fin (bs.length+1) → ℝ) (T : Fin bs.length → ℝ) :
    ∀ᶠ H : ℝ in atTop, ∀ b : ℝ, 0 < b → ∀ α η : ℝ,
    let w := modeW291 P b true (sensorW210 P H b α η)
    let ρ := pad w + (fun o : Option ν[b] => (κ/b) * o.elim (-M) (shift384 P b C R₀ T))
    ∀ z : Option ν[b] → L.K, (∀ o, L.av (z o) = Real.exp (-ρ o)) →
      let ev := ev331 (noise298 P b) σ z
      ∀ j : I, ev (coords675 P b hb j) ∈ L.int ∧
        (1-z none) * ev (coords675 P b hb j) ∈ L.int := by
  filter_upwards [margin395 P κ M (targets384 C R₀ T)] with H hH
  intro b hpos α η w ρ z hz ev
  have hw (i : D) (j : Fin (bs.length+1)) :
      ev (edge333 P b (ins331 (noise298 P b)) i j) ∈ L.int ∧
        (1-z none) * ev (edge333 P b (ins331 (noise298 P b)) i j) ∈ L.int := by
    unfold ev
    rw [pulseEval396]
    let k := some (pulse290 P b i j)
    have h : max 0 (κ*M) / b < ρ k := hH b hpos α η i j
    have h0 : 0 ≤ max 0 (κ*M) / b := div_nonneg (le_max_left ..) hpos.le
    have h1 : (κ/b)*M ≤ max 0 (κ*M) / b := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (le_max_right ..) hpos.le
    have h2 : z k ∈ L.int := by
      rw [L.mem_int,hz,Real.exp_le_one_iff]
      exact neg_nonpos.mpr (h0.trans h.le)
    refine ⟨h2,?_⟩
    rw [sub_mul,one_mul]
    apply L.int.sub_mem h2
    rw [L.mem_int,map_mul,hz,hz,← Real.exp_add,Real.exp_le_one_iff]
    change -(0+(κ/b)*(-M)) + -(ρ k) ≤ 0
    linarith
  intro j
  obtain ⟨q,rfl⟩ := hb.surjective j
  rw [coords675,label662]
  rcases q with i | ⟨j,i⟩
  · exact hw i 0
  · exact hw i j.succ

variable [CharZero F] [IsAlgClosed F]

theorem reverse688 (a : K →+* F) (z : Option ν[b] → L.K)
    (hf : ∀ c, L.av (σ c) ≤ 1) (hz : ∀ o ∈ U₀, L.av (z (some o)) = 1)
    (x : P.Assign b) (j : ℕ) (i : D) :
    ev331 U₀ σ z (reverse676 P b a x j i) ∈ L.int := by
  unfold reverse676
  split
  · rename_i h
    rw [dual676,map_add,map_mul,ev331,MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_C,
      MvPolynomial.eval₂Hom_X']
    refine L.int.add_mem (hf _) (L.int.mul_mem (hf _) ?_)
    change L.av (z (some (.inl ⟨i,(Fin.rev ⟨j,h⟩ : Fin bs.length).castSucc,some (P.core i)⟩)))⁻¹ ≤ 1
    rw [map_inv₀,hz _ (mem432 P b i _ (P.core i)),inv_one]
  · rw [map_zero]
    exact L.int.zero_mem

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.pulses688
#print axioms Erdos366.Skeleton.Neutral.reverse688
