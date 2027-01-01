import SK1162Taps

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


open Finset Sensor Profile Asymptotic ScaledModel
attribute [local instance] Cone.costs Test1162.fx Test1162.nx
set_option maxHeartbeats 30000000
set_option maxRecDepth 100000

/-- Spectral 5.6 on the actual cascade, with the same translated
extensions as in 5.5. The free choice of a low floor is represented
by the reserve F. B is chosen before the step and all local data. -/
def sourcePerturbation56 : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {b : ℕ} {T' : Fin b → Test1162 K}
    (A₀ : Cascade1162 T') (δ : Fin (A₀.n+1) → Fin A₀.m → ℝ) (R c : ℝ),
    0 < R → 0 < c →
    ∃ F B : ℝ, 0 ≤ F ∧ 0 ≤ B ∧ ∀ᶠ S : ℝ in atTop,
    ∀ (v : FinPlace K) (κ : ℝ) (L : ScaledModel v κ)
      (P : Finset Nat.Primes) (G₀ : Type) [Field G₀] [CharZero G₀] [IsAlgClosed G₀]
      (η : K →+* G₀) (σ : G₀ →+* L.B)
      (T₀ : L.ι → Type) [∀ j, Finite (T₀ j)] [∀ j, Nonempty (T₀ j)]
      (Δ : ∀ m, ProbeCalculus.Internal.Ctx (L.lab m).series (fun z => T₀ (m,z)))
      (v₁ : ∀ j, T₀ j → ∀ u, (T' u).X), extends1162 L S Δ T' v₁ →
    let N := A₀.n
    let D := Fin A₀.m
    let I := A₀.sector
    let l := A₀.edge
    let h := levels1162 A₀ S
    let t := start1162 A₀ S
    let a := clock967 (N:=N) t S
    let T := drop967 (N:=N) t S (S^2)
    let w := coeff962 l δ T
    let levels := fun p : Fin (N+1) × D => height961 h a p.1 p.2
    let data := signal1162 A₀ η
    let X : L.ι → Type := fun _ => values1035 data
    let A := fun _ : L.ι => Env.atom I (values1035 data)
    let p := actual1035 data v₁
    let g := fun (k : Fin N) (i : D) (v' : values1035 data) => v'.val (k,i)
    let proj := fun _ : L.ι => (id : values1035 data → values1035 data)
    let shift := max t ((N:ℝ)*S + F) - t
    ∀ (J : Type) [Fintype J] (ρ : Fin N → D → J → D)
      (τ : Fin N → D → J → G₀ →+* G₀) (inv : Fin N → D → J → Bool)
      (e : Fin N → D → J → L.I → L.B)
      (M : Fin N → L.I → Matrix D D L.B)
      (v₀ : D → L.I → L.B),
    (∀ k i, ∀ᶠ m in L.u, ∀ s, (L.lab m).av (e k i s m) ≤ Real.exp (-(c*S/L.b m))) →
    (∀ k, ∀ᶠ m in L.u, ∀ t i, (L.lab m).av (M k m t i) ≤
      Real.exp (-(safe936 (w k.succ) R t i/L.b m))) →
    (∀ i, ∀ᶠ m in L.u, (L.lab m).av (v₀ i m) = Real.exp (-(w 0 i/L.b m))) →
    ∀ d : D → L.ι → ℕ,
    let f₀ := fun k i => signal1017 P σ proj (Fin (N+1) × D) (g k i)
    let y₀ := fun (k : Fin N) i s => component1018 P σ proj (k.castSucc,ρ k i s)
      (g k (ρ k i s)) (τ k i s) (inv k i s)
    let n₀ := fun k i => letter998 (X:=X) P G₀ σ (Fin (N+1) × D) (k,i) false
    let x₀ := fun k : Fin N => rawInput984 (f₀ k) (n₀ k.castSucc) (e k) (y₀ k)
    let z₀ := raw983 x₀ (n₀ (Fin.last N)) M
    let q := fun j => ∑ i, (finite991 (L.series.lab j) (fun s => v₀ i j.1 * z₀ 0 i j s) (d i j)).atSite (up (S^2))
    let Q := fun j => (q j).comap (fun z : T₀ j × (Fin (N+1) × D → alphabet998 L P j) => (p j z.1,z.2))
    let r := fun i => baseline952 (S^2) (fun k => height961 h a k i) (fun k => T k*l k i)
    let sen := fun m => sensor1037 I (fun z => alphabet998 L P (m,z)) levels (Δ m) (fun z => Q (m,z))
    let win := fun m => window1037 ((Δ m).shift (fun _ => up shift))
      (layers1042 I A σ proj l (fun k i => h k i + shift) g m) (fun z => p (m,z))
    let base := baseline1038 L I P levels r
    let U₀ := LocalModel.U L.B
    (∀ᶠ m in L.u, Tendsto (sen m) U₀ (𝓝 (real1046 U₀ (sen m))) ∧
      Tendsto (win m) U₀ (𝓝 (real1046 U₀ (win m)))) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ m in L.u,
      real1046 U₀ (sen m) - base m - real1046 U₀ (win m) ≤
        -(∑ k, ∑ i, I.mass * δ k i/l k i) + I.mass * B/S + ε

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.sourcePerturbation56
