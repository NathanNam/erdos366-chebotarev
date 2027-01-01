import SK1162Local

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


open Finset Real Sensor Profile Asymptotic ScaledModel ProbeCalculus.World
attribute [local instance] Cone.costs OAI.NumberTheory.Beal.bose
set_option maxHeartbeats 22000000
set_option maxRecDepth 92000

/-- Spectral 3869–3878. The data are the typed integral signal table
of 3542–47. The hypotheses on the ambient context record the available
tap depths from 3546 and 3856. The order of the quantifiers puts the
bound before S and before all systems, contexts and coefficients.
J indexes the error terms. Using arbitrary field endomorphisms and
independent inversion includes the simultaneous conjugate choice.
Any finite cut is allowed, so in particular cuts through at least b²−1. -/
def spectral56 : Prop :=
  ∀ {N : ℕ} {D : Type} [Fintype D] [Nonempty D]
    (l : Fin (N+1) → D → ℝ) (R α c C : ℝ),
    (∀ k : Fin (N+1), Function.Injective (l k)) →
    0 < R → 0 ≤ α → 0 < c → 0 ≤ C →
    (∀ i, StrictMono fun k => l k i) → (∀ k i, 0 < l k i) →
    ∃ F B : ℝ, α ≤ F ∧ 0 ≤ B ∧ ∀ᶠ S : ℝ in atTop,
    ∀ (K : Type) [Field K] [NumberField K] (v : FinPlace K) (κ : ℝ)
      (L : ScaledModel v κ) (I : Sector) (V : Type) [Finite V] [Nonempty V],
    ∀ (P : Finset Nat.Primes) (G₀ : Type) [Field G₀] [CharZero G₀] [IsAlgClosed G₀]
    (σ : G₀ →+* L.B),

    ∀ t : ℝ, t ≤ C*S →
    ∀ δ : Fin (N+1) → D → ℝ, (∀ k i, |δ k i| ≤ α) →
    ∀ h : Fin N → D → ℝ, (∀ k i, |h k i - clock967 t S k.castSucc| ≤ α) →
    let a := clock967 (N:=N) t S
    let T := drop967 (N:=N) t S (S^2)
    let w := coeff962 l δ T
    let levels := fun p : Fin (N+1) × D => height961 h a p.1 p.2
    ∀ (T₀ : L.ι → Type) [∀ j, Finite (T₀ j)] [∀ j, Nonempty (T₀ j)]
      (Γ : ProbeCalculus.Internal.Ctx L.series T₀) (v₁ : ∀ j, T₀ j → V)
      (data : Fin N → D → V → G₀),
    (∀ k i, Γ.Typed I (fun j z => data k i (v₁ j z))) →
    (∀ k i v', IsIntegral ℤ (data k i v')) →
    (∀ (k : Fin N) i, Γ.At (fun _ => up (clock967 t S k.castSucc - α))
      (fun j z => data k i (v₁ j z))) →
    let X : L.ι → Type := fun _ => values1035 data
    let A := fun _ : L.ι => Env.atom I (values1035 data)
    let p := actual1035 data v₁
    let g := fun (k : Fin N) (i : D) (v' : values1035 data) => v'.val (k,i)
    let proj := fun _ : L.ι => (id : values1035 data → values1035 data)
    let shift := max t ((N:ℝ)*S + F) - t
    ∀ Δ : ∀ m, ProbeCalculus.Internal.Ctx (L.lab m).series (fun z => T₀ (m,z)),
    ProbeCalculus.Internal.Ctx.Slices (L:=fun m => (L.lab m).series) (u:=L.u) Γ Δ →
    ∀ (J : Type) [Fintype J] (ρ : Fin N → D → J → D)
      (τ : Fin N → D → J → G₀ →+* G₀) (inv : Fin N → D → J → Bool)
      (e : Fin N → D → J → L.I → L.B)
      (M : Fin N → L.I → Matrix D D L.B)
      (v₀ : D → L.I → L.B),
    (∀ k i, ∀ᶠ m in L.u, ∀ s, (L.lab m).av (e k i s m) ≤ exp (-(c*S/L.b m))) →
    (∀ k, ∀ᶠ m in L.u, ∀ t i, (L.lab m).av (M k m t i) ≤
      exp (-(safe936 (w k.succ) R t i/L.b m))) →
    (∀ i, ∀ᶠ m in L.u, (L.lab m).av (v₀ i m) = exp (-(w 0 i/L.b m))) →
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
#print axioms Erdos366.Skeleton.Neutral.spectral56
