import SK1286End
import SK1158Space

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


open Finset WindowPrice Asymptotic ScaledModel Real LocalModel
attribute [local instance] Cone.costs OAI.NumberTheory.Beal.bose Test1162.fx Test1162.nx Page1181.fx Page1181.nx
set_option maxHeartbeats 11500000
set_option maxRecDepth 68000
variable {K F : Type} [Field K] [NumberField K] [Field F]
    {v : FinPlace K} {κ : ℝ} {n : ℕ} {A : Fin n → Test1162 K}
    {φ : InfinitePlace K → (K →+* ℂ)} (Q : Partition1162 A φ)
    {a : ℝ} (pp : ∀ i, Page1181 (A i) a)
    (P₀ : Finset Nat.Primes) (U : ∀ i, Win K (signal1256 Q i))
    (b : ℕ) (w : P₀ → F) (e : K →+* F)
open Gauss PowerPrice Erdos366.Noise
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped BigOperators


variable (S c off : ℝ)
open Erdos366.Chain Erdos366.Head Erdos366.Sim

def count1287 :=
  Nat.card (Σ i, piece1268 Q U i) + Nat.card (Ordinary1178 Q) + Nat.card (edge1276 Q)

theorem card1287 (L : Type) [Finite L] :
    Nat.card (joint1276 Q pp U L) =
      Nat.card (sample1254 pp) * Nat.card L ^ count1287 Q U := by
  let h : noises1276 Q L ≃ (edge1276 Q → L) :=
    ⟨fun x t => x t.1 t.2.1 t.2.2,fun x u i j => x ⟨u,i,j⟩,fun _ => rfl, fun _ => rfl⟩
  change Nat.card ((sample1254 pp × pool1267 (piece1268 Q U) L) × noises1276 Q L) = _
  rw [Nat.card_prod,Nat.card_prod,Nat.card_congr (pairs1267 (piece1268 Q U) L),
    Nat.card_congr h,Nat.card_prod]
  simp only [count1287,Nat.card_fun,Nat.card_fin,pow_one,pow_add,mul_assoc]

theorem negligible1287 :
    Tendsto (fun t : ℕ => log (Nat.card (bundle1279 Q pp P₀ U t)) / t) atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℕ => log (Nat.card (sample1254 pp)) / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have g := h.add ((letterLimit1158 P₀).const_mul (count1287 Q U : ℝ))
  rw [mul_zero,add_zero] at g
  refine g.congr' (.of_forall fun t => ?_)
  have : Nonempty (letters996 P₀ t) := ⟨fun _ => ⟨0,zero_lt_one.trans (Seed.one_lt_q ..)⟩⟩
  have ha : (0:ℝ) < Nat.card (sample1254 pp) := Nat.cast_pos.mpr Nat.card_pos
  have hb : (0:ℝ) < Nat.card (letters996 P₀ t) := Nat.cast_pos.mpr Nat.card_pos
  change _ + _ = log (Nat.card (joint1276 Q pp U (letters996 P₀ t))) / t
  rw [card1287,Nat.cast_mul,Nat.cast_pow,log_mul ha.ne' (by positivity),log_pow]
  ring


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.count1287
#print axioms Erdos366.Skeleton.Neutral.card1287
#print axioms Erdos366.Skeleton.Neutral.negligible1287
