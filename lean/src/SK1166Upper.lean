import SK1036End
import SK1166PowerBase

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

/-- Spectral 5.5 upper estimate at fixed S, with the same diagonal sensor
and the actual truncation. No auxiliary signals are introduced. -/
theorem upper1166
    (l : Fin (N+1) → D → ℝ) (r₀ α C : ℝ)
    (hi : ∀ k : Fin N, Function.Injective (l k.succ))
    (h₀ : 0 < r₀) (ha : 0 ≤ α) (hC : 0 ≤ C)
    (horder : ∀ i, StrictMono fun k => l k i) (hl : ∀ k i, 2*r₀ ≤ l k i) :
    let F := reserve977 α 1 r₀ (Fintype.card D)
    let B := width977 α 1 r₀ (Fintype.card D)
    ∀ᶠ S : ℝ in atTop,
    ∀ (K : Type) [Field K] [NumberField K] (v : FinPlace K) (κ : ℝ)
      (L : ScaledModel v κ) [WindowLaws L] [Bose] (I : Sector) (Y : Type) [Finite Y] [Nonempty Y],
    ∀ (P : Finset Nat.Primes) (G₀ : Type) [Field G₀] [CharZero G₀] [IsAlgClosed G₀]
    (σ : G₀ →+* L.B),

    ∀ t : ℝ, t ≤ C*S →
    ∀ h : Fin N → D → ℝ, (∀ k i, |h k i - clock967 t S k.castSucc| ≤ α) →
    let a := clock967 (N:=N) t S
    let T := drop967 (N:=N) t S (S^2)
    let levels := fun p : Fin (N+1) × D => height961 h a p.1 p.2
    ∀ (T₀ : L.ι → Type) [∀ j, Finite (T₀ j)] [∀ j, Nonempty (T₀ j)]
      (Γ : ProbeCalculus.Internal.Ctx L.series T₀) (v₁ : ∀ j, T₀ j → Y)
      (data : Fin N → D → Y → G₀),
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
    let Δ := Γ.shift (fun _ => up shift)
    let windows := windows1019 I A σ proj ⊥ l (fun k i => h k i + shift) g
    ∀ V : Fin (N+1) → D → L.I → L.B,
    (∀ k i, ∀ᶠ m in L.u, (L.lab m).av (V k i m) = exp (-(T k*l k i/L.b m))) →
    let M := fun (k : Fin N) (m : L.I) => Matrix.diagonal (fun i => V k.succ i m)
    let f₀ := fun k i => signal1017 P σ proj (Fin (N+1) × D) (g k i)
    let n₀ := fun k i => letter998 (X:=X) P G₀ σ (Fin (N+1) × D) (k,i) false
    let x₀ := fun (k : Fin N) i j z => f₀ k i j z + n₀ k.castSucc i j z
    let z₀ := raw983 x₀ (n₀ (Fin.last N)) M
    let q := fun j => ∑ i, (finite991 (L.series.lab j)
      (fun z : T₀ j × (Fin (N+1) × D → alphabet998 L P j) =>
        V 0 i j.1 * z₀ 0 i j (p j z.1,z.2)) (last999 (L.b j.1))).atSite (up (S^2))
    (rawBill1009 L.series I (alphabet998 L P) levels Γ.b q Γ.A - Γ.price) -
      (Asymptotic.mk L.U (fun j => I.mass * (∑ p : P, log (size995 p.val (L.b j.1))) *
        ∑ k, levels k) +
        ∑ i, toll L I (baseline952 (S^2) (fun k => height961 h a k i) (fun k => T k*l k i))) -
      Δ.eval windows p ≤
      Asymptotic.const L.U (I.mass * (Fintype.card D *
        ((2:ℝ) * ((N+1:ℕ):ℝ) * (4*(4*B)^2/S)))) := by
  intro F B
  filter_upwards [cascade1036 l 1 r₀ α 1 C hi one_pos h₀ ha one_pos hC horder hl]
    with S hp K iK iN v κ L iW iB I Y iY nY P G₀ iG iCh iA σ t ht h hh
      a T levels T₀ tF tX Γ v₁ data hg hint hat X A p g proj shift Δ windows V hV
      M f₀ n₀ x₀ z₀ q
  let δ : Fin (N+1) → D → ℝ := fun _ _ => 0
  have hd (k i) : |δ k i| ≤ α := by simpa only [δ,abs_zero] using ha
  let w := coeff962 l δ T
  have hm (k : Fin N) : ∀ᶠ m in L.u, ∀ t i, (L.lab m).av (M k m t i) ≤
      exp (-(safe936 (w k.succ) 1 t i/L.b m)) := by
    filter_upwards [eventually_all.mpr (hV k.succ)] with m hv j i
    by_cases e : j = i
    · subst j
      simp only [M,Matrix.diagonal_apply_eq,safe936,w,coeff962,δ,add_zero]
      exact (hv i).le
    · rw [show M k m j i = 0 from Matrix.diagonal_apply_ne _ e,map_zero]
      exact (exp_pos _).le
  have h₁ (i) : ∀ᶠ m in L.u, (L.lab m).av (V 0 i m) = exp (-(w 0 i/L.b m)) := by
    simpa only [w,coeff962,δ,add_zero] using hV 0 i
  let ρ : Fin N → D → Empty → D := fun _ _ => Empty.elim
  let τ : Fin N → D → Empty → G₀ →+* G₀ := fun _ _ => Empty.elim
  let inv : Fin N → D → Empty → Bool := fun _ _ => Empty.elim
  let e : Fin N → D → Empty → L.I → L.B := fun _ _ => Empty.elim
  have he (k i) : ∀ᶠ m in L.u, ∀ s, (L.lab m).av (e k i s m) ≤ exp (-(1*S/L.b m)) :=
    .of_forall fun _ s => Empty.elim s
  let y₀ := fun (k : Fin N) i s => component1018 P σ proj (k.castSucc,ρ k i s)
      (g k (ρ k i s)) (τ k i s) (inv k i s)
  let input := fun k : Fin N => rawInput984 (f₀ k) (n₀ k.castSucc) (e k) (y₀ k)
  have hx : input = x₀ := by
    funext k i j z
    simp only [input,rawInput984,Fintype.sum_empty,add_zero,x₀]
  let q' := fun j => ∑ i, (finite991 (L.series.lab j)
    (fun z => V 0 i j.1 * raw983 input (n₀ (Fin.last N)) M 0 i j z)
    (last999 (L.b j.1))).atSite (up (S^2))
  have hq : (fun j => (q' j).comap (fun z : T₀ j × (Fin (N+1) × D → alphabet998 L P j) =>
        (p j z.1,z.2))) = q := by
    funext j
    simp only [q',Body.comap_sum,Leg.comap_atSite,finiteComap1166,hx,q,z₀,Function.comp_def]
  have hz : ∑ k, ∑ i, δ k i/l k i = 0 := by simp [δ]
  have hraw := hp K v κ L I Y P G₀ σ t ht δ hd h hh T₀ Γ v₁ data hg hint hat
    Empty ρ τ inv e M (V 0) he hm h₁ (fun _ j => last999 (L.b j.1))
  rw [← hq]
  rw [hz,sub_zero] at hraw
  exact hraw

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.upper1166
