import SK1306End
import SK1184End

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

open Degree
attribute [local instance] Roots1292.field Roots1292.nf Roots1292.gal Degree.penaltyTheory
set_option maxHeartbeats 1510000
variable {m : ℕ} (G : ∀ j, Roots1292 K P₀ m j)
  (Y : ∀ j, Rig (G j).F (bundle1279 Q pp P₀ U j) (coords1262 Q))
  (he : ∀ j, (Y j).env = env1276 Q pp U (letters996 P₀ j))
  (hc : ∀ j, (Y j).coeff = array1279 Q pp P₀ U j (G j).w (G j).ι)

attribute [local instance] signChoices1282
open Erdos366.Prices.Cut Erdos366.Prices.LocalCost Erdos366.Prices.Other
variable [Nonempty P₀] (hne : Nonempty (Ordinary1178 Q) ∨ Nonempty (Fin Q.k))
variable (W : (K →+* ℂ) → ∀ u, Plan692 (edgeVars1286 Q u) (col1276 Q u) (levels1276 Q u))
    (R : ∀ τ u, Run692 K (W τ u) τ)
    (Z : (K →+* ℂ) → ∀ u, Matrix (col1276 Q u) (col1276 Q u) (MvPolynomial (edgeVars1286 Q u) K))


variable (D₀ : PairData181)
  (Z₀ : Zoom (system196 D₀ (algebraMap K (AlgebraicClosure K)) (embedding196 K))) (v₀ : FinPlace K)
  (α β δ H : ℝ)
local notation "A₀" => system196 D₀ (algebraMap K (AlgebraicClosure K)) (embedding196 K)

def raw1307 (j : ℕ) :=
  if hj : 0 < j then sumTrial1296 Q pp P₀ U S off G Y β j hj
    (size1281 Q pp P₀ U j (Classical.arbitrary P₀) hne)
    (separated1296 Q pp P₀ U S off β j) else (Y j).trial

def sample1307 (j : ℕ) :=
  samples1143 (D:=col1276 Q) (N:=levels1276 Q)
    (lift1280 Q pp P₀ U j (G j).ι) (word1135 P₀ j (G j).w)

def mirror1307 (j : ℕ) (v : InfinitePlace (G j).F) (u : Fin Q.k) :=
  mirror1125 v.embedding (sample1307 Q pp P₀ U G j u)

def state1307 (κ : ℝ) (j : ℕ) (v : InfinitePlace (G j).F) :=
  let τ := v.embedding.comp (G j).ι
  let s := change1076 (W τ) (radius1291 Q pp P₀ U j α τ)
    (P:=Mark1106 (col1276 Q) (last999 j))
  let e := addFee1158 (D:=col1276 Q) (N:=levels1276 Q) (n:=last999 j)
    (auxPay1173 (ι:=coords1262 Q) (modes1297 Q) (mass1297 Q U)
      (α+1/2) j (bundle1279 Q pp P₀ U j))
  state1075 (clean1298 Q pp P₀ U j S α δ) (s + (j:ℝ) • e) κ j H

def price1307 (κ : ℝ) (j : ℕ) (hj : 0 < j) (v : InfinitePlace (G j).F)
    (p : PriceAt D₀.r.field) :=
  let T := sumTrial1296 Q pp P₀ U S off G Y β j hj
    (size1281 Q pp P₀ U j (Classical.arbitrary P₀) hne)
    (separated1296 Q pp P₀ U S off β j)
  let τ := v.embedding.comp (G j).ι
  let A := system196 D₀ (G j).ι ((embedding196 K).comp (G j).σ)
  (pert1183 A (levels1276 Q) T (sample1307 Q pp P₀ U G j) (mirror1307 Q pp P₀ U G j v)
    (last999 j) (S^2) j (W τ) (R τ) p (state1307 Q pp P₀ U S G W α δ H κ j v)).cost T.env

theorem joint1307 (κ η : ℝ) (he : 0 < η) :
    ∀ᶠ i in Z₀.U,
      let j := Z₀.b i
      let hj := Z₀.b_pos i
      let y := clean1298 Q pp P₀ U j S α δ
      let J₀ := (trial1297 Q pp P₀ U S off G Y hne β j hj).price (A₀).arena
      let p := (A₀).lab (Z₀.cold v₀ i)
      (J₀ p y ≤ J₀ (A₀).cold y ∧ J₀ (A₀).cold y < J₀ p y + η) ∧
      ∀ v : InfinitePlace (G j).F,
        let P := price1307 Q pp P₀ U S off G Y hne W R D₀ α β δ H κ j hj v
        P (A₀).cold < P p + η := by
  let T := raw1307 Q pp P₀ U S off G Y hne β
  let r := sample1307 Q pp P₀ U G
  let c := mirror1307 Q pp P₀ U G
  let φ := fun j (v : InfinitePlace (G j).F) => v.embedding.comp (G j).ι
  have hx := shared1184 D₀ Z₀ v₀ (fun j => (G j).ι) (fun j => (G j).σ)
    (levels1276 Q) T r c (fun j => last999 j) (fun _ => S^2)
    (fun j v => W (φ j v)) φ (fun j v => R (φ j v))
    (state1307 Q pp P₀ U S G W α δ H κ) η he
  let L := fun j => extend197 (G j).σ
    (joint1106 (levels1276 Q) (T j) (r j) (last999 j) (S^2)
      (integral1145 P₀ j (G j).w (G j).hw (lift1280 Q pp P₀ U j (G j).ι)
        (allIntegral1296 Q pp P₀ U G j)))
  have := Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K)
  have hcore : Gauss.Core (A₀) := core196 D₀ _ _
  have hy := @losses1183 K (AlgebraicClosure K) _ _ _ _ (A₀) Z₀ v₀ (valid196 hcore) (fun _ => Unit) (fun _ => inferInstance)
    (fun j _ => Layout1106 (col1276 Q) (levels1276 Q) (vars1291 Q pp P₀ U j) (last999 j))
    (fun j _ => bundle1279 Q pp P₀ U j) (fun _ _ => inferInstance)
    (fun _ _ => inferInstance) (fun _ _ => inferInstance) (fun j _ => L j)
    (fun j _ => clean1298 Q pp P₀ U j S α δ) η he
  filter_upwards [hx,hy] with i hi hc
  intro j hj y J₀ p
  have eq : T j = sumTrial1296 Q pp P₀ U S off G Y β j hj
      (size1281 Q pp P₀ U j (Classical.arbitrary P₀) hne)
      (separated1296 Q pp P₀ U S off β j) := by
    unfold T raw1307
    rw [dite_eq_left hj]
  have hl : L j = trial1297 Q pp P₀ U S off G Y hne β j hj := by
    unfold L
    rw [eq]
    rfl
  refine ⟨⟨hcore.price_le _ _ _,?_⟩,?_⟩
  · have h := hc ()
    change (A₀).coldPrice (L j) y < (L j).price (A₀).arena p y + η at h
    rw [hl] at h
    exact h
  intro v
  have h := hi v 0
  dsimp only [price1184] at h
  simp only [sub_zero,show T (Z₀.b i) = _ from eq] at h
  exact h


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.raw1307
#print axioms Erdos366.Skeleton.Neutral.sample1307
#print axioms Erdos366.Skeleton.Neutral.mirror1307
#print axioms Erdos366.Skeleton.Neutral.state1307
#print axioms Erdos366.Skeleton.Neutral.price1307
#print axioms Erdos366.Skeleton.Neutral.joint1307
