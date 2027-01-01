import SK1049End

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
attribute [local instance] Cone.costs
variable {D : Type} [Fintype D] {N : ℕ}
set_option maxHeartbeats 1800000
set_option maxRecDepth 74000

theorem perturbed1050
    (l : Fin (N+1) → D → ℝ) (R r₀ α c C : ℝ)
    (hi : ∀ k : Fin N, Function.Injective (l k.succ))
    (hr : 0 < R) (h₀ : 0 < r₀) (ha : 0 ≤ α) (hc : 0 < c) (hC : 0 ≤ C)
    (horder : ∀ i, StrictMono fun k => l k i) (hl : ∀ k i, 2*r₀ ≤ l k i) :
    let F := reserve977 α R r₀ (Fintype.card D)
    let B := width977 α R r₀ (Fintype.card D)
    ∀ᶠ S : ℝ in atTop,
    ∀ (K : Type) [Field K] [NumberField K] (v : FinPlace K) (κ : ℝ)
      (L : ScaledModel v κ) [WindowLaws L] [Bose] (I : Sector) (V : Type) [Finite V] [Nonempty V],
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
    let E := I.mass * (Fintype.card D *
        ((2:ℝ) * ((N+1:ℕ):ℝ) * (4*(4*B)^2/S)) - ∑ k, ∑ i, δ k i/l k i)
    let extra := fun j => Body.tap (L.series.lab j) (0-up shift) (p j)
    Γ.Free extra ∧
    (∃ Δ : ∀ m, ProbeCalculus.Internal.Ctx (L.lab m).series (fun z => T₀ (m,z)),
      ProbeCalculus.Internal.Ctx.Slices (L:=fun m => (L.lab m).series) (u:=L.u) (Γ.more extra) Δ ∧
      ∀ᶠ m in L.u, ((Δ m).shift (fun _ => up shift)).Assigns
        (fun z => A (m,z)) (fun z => p (m,z))) ∧
    ∀ b : ∀ j, Body (L.series.lab j) (T₀ j), Γ.Free b →
    ∀ Δ : ∀ m, ProbeCalculus.Internal.Ctx (L.lab m).series (fun z => T₀ (m,z)),
    ProbeCalculus.Internal.Ctx.Slices (L:=fun m => (L.lab m).series) (u:=L.u) (Γ.more b) Δ →
    let sen := fun m => sensor1037 I (fun z => alphabet998 L P (m,z)) levels (Δ m) (fun z => Q (m,z))
    let win := fun m => window1037 ((Δ m).shift (fun _ => up shift))
      (layers1042 I A σ proj l (fun k i => h k i + shift) g m) (fun z => p (m,z))
    let base := baseline1038 L I P levels r
    let U₀ := LocalModel.U L.B
    (∀ᶠ m in L.u, Tendsto (sen m) U₀ (𝓝 (real1046 U₀ (sen m))) ∧
      Tendsto (win m) U₀ (𝓝 (real1046 U₀ (win m)))) ∧
    Tendsto (fun m => max (real1046 U₀ (sen m) - base m - real1046 U₀ (win m) - E) 0)
      L.u (𝓝 0) := by
  intro F B
  have hf : α ≤ F := le_add_of_nonneg_right (by positivity)
  filter_upwards [eventually_ge_atTop (0:ℝ),
    cascade1036 l R r₀ α c C hi hr h₀ ha hc hC horder hl] with
    S hs hp K iK iN v κ L iW iB I V iV nV P G₀ iG iCh iA σ t ht δ hd h hh
      a T w levels T₀ tF tX Γ v₁ data hg hint hat X A p g proj shift J iJ
      ρ τ inv e M v₀ he hm hv d f₀ y₀ n₀ x₀ z₀ q Q r E extra
  obtain ⟨hlocal,hfloor⟩ := assignment1035 data v₁ I t S α F hs hf hg hat
  have hx : (Γ.shift (fun _ => up shift)).Assigns A p :=
    assign1029 hlocal hfloor (t:=shift) (by
      unfold shift
      linarith only [le_max_right t ((N:ℝ)*S + F)])
  have hhx := assignSlices1048 (C:=fun m => (L.lab m).series) (u:=L.u)
    (T:=T₀) (X:=fun m z => X (m,z)) (A:=fun m z => A (m,z)) (Γ:=Γ) (p:=p) shift hx
  refine ⟨hhx.1,hhx.2,?_⟩
  intro b hb Δ hΔ
  have hx' : ((Γ.more b).shift (fun _ => up shift)).Assigns A p := by
    rw [ProbeCalculus.Internal.Ctx.shift_more]
    exact hx.ext ((Γ.shift _).more_ext _)
  have hfreq (k : Fin (N+1)) (i : D) : 0 < l k i := (by positivity : 0 < 2*r₀).trans_le (hl k i)
  refine scaleLimits1049 I σ proj l (fun k i => h k i + shift) g hfreq P levels r
    shift hx' hΔ Q E ?_
  rw [sensorFree1047 I (alphabet998 L P) levels hb Q,windowFree1047 hb]
  exact hp K v κ L I V P G₀ σ t ht δ hd h hh T₀ Γ v₁ data hg hint hat
    J ρ τ inv e M v₀ he hm hv d

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.perturbed1050
