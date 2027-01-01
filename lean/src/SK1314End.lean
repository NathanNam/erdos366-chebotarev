import SK1313End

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
variable (hne : Nonempty (Ordinary1178 Q) ∨ Nonempty (Fin Q.k))
variable (W : (K →+* ℂ) → ∀ u, Plan692 (edgeVars1286 Q u) (col1276 Q u) (levels1276 Q u))
    (R : ∀ τ u, Run692 K (W τ u) τ)
    (Z : (K →+* ℂ) → ∀ u, Matrix (col1276 Q u) (col1276 Q u) (MvPolynomial (edgeVars1286 Q u) K))


variable (D₀ : PairData181)
  (Z₀ : Zoom (system196 D₀ (algebraMap K (AlgebraicClosure K)) (embedding196 K))) (v₀ : FinPlace K)
  (α β δ H : ℝ)
local notation "A₀" => system196 D₀ (algebraMap K (AlgebraicClosure K)) (embedding196 K)


open Sensor Profile ProbeCalculus.World
variable (τ : K →+* ℂ) (u : Fin Q.k)

def placed1314 (κ : ℝ) (j : ℕ) :=
  state1075 (clean1298 Q pp P₀ U j S α δ) (shift1313 Q pp P₀ U W α τ j) κ j H

theorem realized1314 (κ : ℝ) (j : ℕ) (v : InfinitePlace (G j).F) :
    state1307 Q pp P₀ U S G W α δ H κ j v =
      placed1314 Q pp P₀ U S W α δ H (v.embedding.comp (G j).ι) κ j := rfl

variable [IsGalois ℚ K]
local notation "Ω" => AlgebraicClosure K

theorem installed1314 (κ : ℝ)
    (hl : ∀ k : Fin (W τ u).bs.length, ((W τ u).bs.get k).l = freq1186 (Q.c u) (k.val+1)) :
    ∃ F B : ℝ, 0 ≤ F ∧ 0 ≤ B ∧ ∀ᶠ S : ℝ in atTop,
    let L := Z₀.coldLab v₀
    let σ : Ω →+* L.B := (A₀).arena.emb
    ∀ (T₀ : L.ι → Type) [∀ j, Finite (T₀ j)] [∀ j, Nonempty (T₀ j)]
      (Δ : ∀ m, ProbeCalculus.Internal.Ctx (L.lab m).series (fun z => T₀ (m,z)))
      (v₁ : ∀ j, T₀ j → ∀ t, (A t).X), extends1162 L S Δ A v₁ →
    let N := (Q.c u).n
    let D := Fin (Q.c u).m
    let I := (Q.c u).sector
    let l := (Q.c u).edge
    let h := levels1162 (Q.c u) S
    let t := start1162 (Q.c u) S
    let a := clock967 (N:=N) t S
    let T := drop967 (N:=N) t S (S^2)
    let levels := fun p : Fin (N+1) × D => height961 h a p.1 p.2
    let data := signal1162 (Q.c u) (algebraMap K Ω)
    let X : L.ι → Type := fun _ => values1035 data
    let A := fun _ : L.ι => Env.atom I (values1035 data)
    let p := actual1035 data v₁
    let g := fun (k : Fin N) (i : D) (v' : values1035 data) => v'.val (k,i)
    let proj := fun _ : L.ι => (id : values1035 data → values1035 data)
    let shift := max t ((N:ℝ)*S + F) - t
    let d := fun (_ : D) (j : L.ι) => Fintype.card D * ((Z₀.b j.1)^2-1)
    let slots := fun j => edge1075 (W τ u) (edge1313 Q pp P₀ U u (Z₀.b j))
    let prices := fun j => placed1314 Q pp P₀ U S W α δ H τ κ (Z₀.b j)
    let z : L.I → edgeVars1286 Q u → L.B := fun j => draw1055 Z₀ slots prices j ∘ some
    let gate : L.I → L.B := fun j => draw1055 Z₀ slots prices j none
    let n₀ := fun i => letter998 (X:=X) P₀ Ω σ (Fin (N+1) × D) (Fin.last N,i) false
    let direct := fun (k : Fin N) i => component1018 P₀ σ proj (k.castSucc,i) (g k i) (RingHom.id Ω) false
    let other := fun (k : Fin N) i => component1018 P₀ σ proj (k.castSucc,i) (g k i) (lift1189 τ) true
    let out := result1058 (ps:=(R τ u).ps) (σ.comp (algebraMap K Ω)) z gate direct other n₀
    let q := fun j => ∑ i, (finite991 (L.series.lab j) (fun s => z j.1 ((W τ u).e i) * out i j s) (d i j)).atSite (up (S^2))
    let Q' := fun j => (q j).comap (fun z : T₀ j × (Fin (N+1) × D → alphabet998 L P₀ j) => (p j z.1,z.2))
    let r := fun i => baseline952 (S^2) (fun k => height961 h a k i) (fun k => T k*l k i)
    let sen := fun m => sensor1037 I (fun z => alphabet998 L P₀ (m,z)) levels (Δ m) (fun z => Q' (m,z))
    let win := fun m => window1037 ((Δ m).shift (fun _ => up shift))
      (layers1042 I A σ proj l (fun k i => h k i + shift) g m) (fun z => p (m,z))
    let base := baseline1038 L I P₀ levels r
    let U₀ := LocalModel.U L.B
    (∀ᶠ m in L.u, Tendsto (sen m) U₀ (𝓝 (real1046 U₀ (sen m))) ∧
      Tendsto (win m) U₀ (𝓝 (real1046 U₀ (win m)))) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ m in L.u,
      real1046 U₀ (sen m) - base m - real1046 U₀ (win m) ≤
        -(κ * (∑ i, ∑ j : Fin ((W τ u).bs.length+1), masses1186 (Q.c u) j.val i *
          track691 (W τ u).bs (W τ u).e (W τ u).ρ i j)) + I.mass * B/S + ε := by
  have := Algebra.IsAlgebraic.trans ℚ K Ω
  obtain ⟨F,B,hF,hB,h⟩ := replace1188 (Q.c u) (W τ u) (R τ u) κ H hl
  refine ⟨F,B,hF,hB,?_⟩
  filter_upwards [h] with S hs
  intro L σ T₀ _ _ Δ v₁ he
  exact hs Ω (algebraMap K Ω) (A₀) Z₀ v₀ P₀ (lift1189 τ) T₀ Δ v₁ he
    (fun j => space1313 Q pp P₀ U (Z₀.b j))
    (fun j => edge1313 Q pp P₀ U u (Z₀.b j))
    (fun j => clean1298 Q pp P₀ U (Z₀.b j) S α δ)
    (fun j => shift1313 Q pp P₀ U W α τ (Z₀.b j))
    (fun j => first1313 Q pp P₀ U S α δ u (Z₀.b j))
    (fun j => next1313 Q pp P₀ U W α τ u (Z₀.b j))
    (fun _ j => Fintype.card (col1276 Q u) * ((Z₀.b j.1)^2-1))


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.placed1314
#print axioms Erdos366.Skeleton.Neutral.realized1314
#print axioms Erdos366.Skeleton.Neutral.installed1314
