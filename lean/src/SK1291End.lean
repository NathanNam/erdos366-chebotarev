import SK1290End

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

set_option maxHeartbeats 1700000
set_option maxRecDepth 120000
attribute [local instance] signChoices1282
open Erdos366.Prices.Cut Erdos366.Prices.LocalCost Erdos366.Prices.Other

variable [Nonempty P₀]
abbrev vars1291 := Var (bundle1279 Q pp P₀ U b) (coords1262 Q)
def radius1291 (C₀ : ℝ) (τ : K →+* ℂ) : vars1291 Q pp P₀ U b → ℝ :=
  mixedRadius1176 (fun s => mode1178 Q s = true)
    (radii1177 (arg1178 Q Unit) (temp1178 Q) (mode1178 Q) (denominators1263 Q U)
      (bound1178 Q) τ) (mass1178 Q) (C₀+1/2) b

variable (W : (K →+* ℂ) → ∀ u, Plan692 (edgeVars1286 Q u) (col1276 Q u) (levels1276 Q u))
    (R : ∀ τ u, Run692 K (W τ u) τ)
    (Z : (K →+* ℂ) → ∀ u, Matrix (col1276 Q u) (col1276 Q u) (MvPolynomial (edgeVars1286 Q u) K))

include Z in
theorem full1291 (hφ : ∀ v, InfinitePlace.mk (φ v) = v)
    (hx : ∀ i z, ((U i).x z:K) / ((U i).d:K) = arg1162 (A i.1.1) i.1.2 z)
    (hne : Nonempty (Ordinary1178 Q) ∨ Nonempty (Fin Q.k))
    (κ M C₀ L C ε : ℝ) (hk : 0 < κ) (hM : 0 ≤ M) (hc : 0 ≤ C) (he : 0 < ε)
    (h₀ : ∀ τ u, (W τ u).l = freq1186 (Q.c u) 0)
    (hl : ∀ τ u (j : Fin (W τ u).bs.length), ((W τ u).bs.get j).l = freq1186 (Q.c u) (j.val+1))
    (hC : ∀ {B : Type} [Field B] (d : K →+* B) (τ : B →+* ℂ) u s j i,
      ‖τ (sensor1285 Q pp d u s j i)‖ ≤ C)
    (hfit : ∀ τ u, fit1068 (W τ u) τ (fun _ => C₀) (C+1) ε M (R τ u) (Z τ u)) :
    ∀ᶠ S : ℝ in atTop, ∀ t : Fin Q.k → ℝ, (∀ u, t u ≤ L*S) →
    ∃ m₀ b₀ : ℕ, ∀ (m : ℕ) [NeZero m], m₀ ≤ m → ∀ b ≥ b₀,
    ∀ {B : Type} [Field B] [NumberField B] [IsGalois ℚ B]
      (ι : K →+* B) (ω : B), IsPrimitiveRoot ω m →
    ∀ (w : P₀ → B) (hw : ∀ p : P₀, IsPrimitiveRoot (w p) (gridSize b p.val - 1))
      (V : View Plane (bundle1279 Q pp P₀ U b)) (hV : V.Separates) (site : Ordinary1178 Q → Plane),
    ∃ Y : Rig B (bundle1279 Q pp P₀ U b) (coords1262 Q),
      Y.env = env1276 Q pp U (letters996 P₀ b) ∧ Y.coeff = array1279 Q pp P₀ U b w ι ∧
    ∃ hb : 0 < b, ∃ hs : b^2 ≤ Nat.card (bundle1279 Q pp P₀ U b),
    ∀ pay : vars1291 Q pp P₀ U b → ℝ,
    let T := raw1172 Y b hb hs V hV site
    let g := fun v : InfinitePlace B => v.embedding.comp ι
    let r := samples1143 (D:=col1276 Q) (N:=levels1276 Q)
      (old1171 (H:=pool1268 Q U (letters996 P₀ b)) (D:=col1276 Q) (N:=levels1276 Q)
        (sensor1285 Q pp ι)) (word1135 P₀ b w)
    let hr := integral1145 (D:=col1276 Q) (N:=levels1276 Q) P₀ b w hw
      (old1171 (H:=pool1268 Q U (letters996 P₀ b)) (D:=col1276 Q) (N:=levels1276 Q)
        (sensor1285 Q pp ι)) (fun u s => integral1285 Q pp ι u s.1)
    let c := fun (v : InfinitePlace B) u => mirror1125 v.embedding (r u)
    let s := fun v : InfinitePlace B => change1076 (W (g v)) (radius1291 Q pp P₀ U b C₀ (g v))
      (P:=Mark1106 (col1276 Q) (last999 b))
    let q := payment1128 (D:=col1276 Q) (n:=last999 b) (fun _ _ _ => 1) C₀ b
    let fee := fee1076 (D:=col1276 Q) (N:=levels1276 Q) (J:=vars1291 Q pp P₀ U b) q
    let e := addFee1158 (D:=col1276 Q) (N:=levels1276 Q) (n:=last999 b) pay
    let T₀ := joint1106 (levels1276 Q) T r (last999 b) (S^2) hr
    ∀ (d : PairData181) (jF : B →+* AlgebraicClosure K),
    jF.comp ι = algebraMap K (AlgebraicClosure K) →
    ∀ δ : ℝ, 0 < δ → ∀ u : vars1291 Q pp P₀ U b → ℝ,
    let y := common1076 (N:=levels1276 Q) (fun i => freq1186 (Q.c i)) t S b δ u q
    let S₀ := system196 d ι ((embedding196 K).comp jF)
    let B' := fun v : InfinitePlace B =>
      perturbed1167 S₀ (levels1276 Q) T r (c v) (last999 b) (S^2) b (W (g v)) (R (g v))
        (state1075 y (s v + (b:ℝ) • e) κ b M)
    ∀ V₀ : Finset (FinPlace K),
      let A₀ := system196 d (algebraMap K (AlgebraicClosure K)) (embedding196 K)
      let J₀ := (extend197 jF T₀).price A₀.arena
      let c₀ := J₀ A₀.cold y
      (∑ v ∈ V₀, v.place.weight * (c₀ - A₀.mean v (κ/b) (fun h => J₀ (A₀.lab h) y))) ≤
        ∑ v : InfinitePlace B, (Place.inf v).weight *
          (κ * ((∑ i, effective1288 Q i / 2) + leading1289 Q W (g v) ε) +
           remainder1290 Q pp P₀ U κ b +
           ((Body.view S₀.cold.lab T₀.tap + B' v).cost T₀.env - c₀) +
           (κ/δ) * (J₀ A₀.cold (y + (-δ) • (fee + e)) - c₀)) := by
  have hf := finite1171 (K:=K) W (data1285 Q pp) (fun i => freq1186 (Q.c i)) κ M C₀ L hk hM
    h₀ hl (fun i => positive1186 (Q.c i)) he
  filter_upwards [hf] with S hS t ht
  obtain ⟨m₀,b₀,h⟩ := hS t ht
  refine ⟨m₀,max b₀ 2,?_⟩
  intro m _ hm j hj B _ _ _ ι ω hω w hw V hV site
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hj
  have hj' : 0 < j := lt_of_lt_of_le (by decide : 0 < 2) h₂
  have hs := size1281 Q pp P₀ U j (Classical.arbitrary P₀) hne
  obtain ⟨Y,hE,hY,hA⟩ := arch1282 Q pp P₀ U j w ι hφ hx hw h₂ hs
    (env1276 Q pp U (letters996 P₀ j)) V hV site C₀
  refine ⟨Y,hE,hY,hj',hs,?_⟩
  intro pay T g r hr c s q fee e T₀ d jF hjF δ hδ u y S₀ B' V₀ A₀ J₀ c₀
  have : Nonempty (letters996 P₀ j) := ⟨fun _ => ⟨0,zero_lt_one.trans (Seed.one_lt_q ..)⟩⟩
  let fx₀ : Fintype (bundle1279 Q pp P₀ U j) := inferInstance
  let : Fintype (vars1291 Q pp P₀ U j → Bool) := signChoices1282 Q pp P₀ U j
  have hA' (fx : Fintype (bundle1279 Q pp P₀ U j)) :
      letI : Fintype (bundle1279 Q pp P₀ U j) := fx
      T.Arch ι (radius1291 Q pp P₀ U j C₀) (fun _ => allowance1288 Q j) id := by
    have ee : fx = fx₀ := Subsingleton.elim ..
    subst fx
    exact hA
  have hp := h m hm j h₁ hj' (V:=vars1291 Q pp P₀ U j → Bool) (J:=vars1291 Q pp P₀ U j) (Ξ:=pool1268 Q U (letters996 P₀ j))
    ι (last999 j) (square1289 j hj') g ω hω P₀ w hw (sensor1285 Q pp ι)
    (integral1285 Q pp ι) (fun v => reverse1285 Q pp ι v.embedding)
    C hc (fun v => hC ι v.embedding) (fun v => R (g v)) (fun v => Z (g v))
    (fun v => hfit (g v)) T id (radius1291 Q pp P₀ U j C₀) (fun _ => allowance1288 Q j)
    (hA' _) pay d jF hjF δ hδ u V₀
  refine hp.trans_eq (sum_congr rfl fun v _ => ?_)
  have hn := actual1290 Q pp P₀ U j W κ ε (g v) Y hj' hs V hV site
  exact congrArg (fun x : ℝ => (Place.inf v).weight *
    (x + ((Body.view S₀.cold.lab T₀.tap + B' v).cost T₀.env - c₀) +
      (κ/δ) * (J₀ A₀.cold (y + (-δ) • (fee + e)) - c₀))) hn


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.vars1291
#print axioms Erdos366.Skeleton.Neutral.radius1291
#print axioms Erdos366.Skeleton.Neutral.full1291
