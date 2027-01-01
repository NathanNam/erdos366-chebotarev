import SK1019End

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
set_option maxHeartbeats 30000000
set_option maxRecDepth 74000

theorem varying1020
    (l : Fin (N+1) → D → ℝ) (R r₀ α c C : ℝ)
    (hi : ∀ k : Fin N, Function.Injective (l k.succ))
    (hr : 0 < R) (h₀ : 0 < r₀) (ha : 0 ≤ α) (hc : 0 < c)
    (horder : ∀ i, StrictMono fun k => l k i) (hl : ∀ k i, 2*r₀ ≤ l k i) :
    let F := reserve977 α R r₀ (Fintype.card D)
    let B := width977 α R r₀ (Fintype.card D)
    ∀ᶠ S : ℝ in atTop,
    ∀ (K : Type) [Field K] [NumberField K] (v : FinPlace K) (κ : ℝ)
      (L : ScaledModel v κ) [WindowLaws L] [Bose] (I : Sector) (X : L.ι → Type)
      [∀ j, Finite (X j)] [∀ j, Nonempty (X j)] (A : ∀ j, Env (X j))
      (Z : Type) [Finite Z] (proj : ∀ j, X j → Z),
    ∀ (P : Finset Nat.Primes) (G₀ : Type) [Field G₀] [CharZero G₀] [IsAlgClosed G₀]
    (σ : G₀ →+* L.B),

    ∀ θ H : ℝ, (N:ℝ)*S + F ≤ θ → θ ≤ C*S → S^2 - C*S ≤ H →
    ∀ δ : Fin (N+1) → D → ℝ, (∀ k i, |δ k i| ≤ α) →
    ∀ h : Fin N → D → ℝ, (∀ k i, |h k i - clock967 θ S k.castSucc| ≤ α) →
    let a := bed967 (N:=N) θ S F
    let T := drop967 (N:=N) θ S H
    let w := coeff962 l δ T
    let levels := fun p : Fin (N+1) × D => height961 h a p.1 p.2
    ∀ (bare : Read L.series A) (b : ∀ j, Body (L.series.lab j) (X j)),
    bare.Realizes b →
    ∀ (g : Fin N → D → Z → G₀),
    (∀ k i, ∀ᶠ j in L.U, (A j).Typed I (g k i ∘ proj j)) → (∀ k i z, IsIntegral ℤ (g k i z)) →
    (∀ (k : Fin N) i, Read.tap (up (clock967 θ S k.castSucc - α)) (fun j => g k i ∘ proj j) ≤ bare) →
    let windows := windows1019 I A σ proj bare l h g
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
    let q := fun j => ∑ i, (finite991 (L.series.lab j) (fun s => v₀ i j.1 * z₀ 0 i j s) (d i j)).atSite (up H)
    (bill989 L.series I (alphabet998 L P) levels b q A - bare.cost) -
      (Asymptotic.mk L.U (fun j => I.mass * (∑ p : P, log (size995 p.val (L.b j.1))) *
        ∑ k, levels k) +
        ∑ i, toll L I (baseline952 H (fun k => height961 h a k i) (fun k => T k*l k i))) -
      (windows.cost - bare.cost) ≤
      Asymptotic.const L.U (I.mass * (Fintype.card D *
        ((2:ℝ) * ((N+1:ℕ):ℝ) * (4*(4*B)^2/S)) - ∑ k, ∑ i, δ k i/l k i)) := by
  intro F B
  filter_upwards [uniformFinite1002 l R r₀ α c C hi hr h₀ ha hc horder hl] with
    S hp K iK iN v κ L iW iB I X iF iX A Z iZ proj P G₀ iG iCh iA σ θ H ht hθ hH δ hd h hh
      a T w levels bare b hbody g hg hint hgt windows J inst ρ τ inv e M v₀ he hm hv d
      f₀ y₀ n₀ x₀ z₀ q
  have hb : bare ≤ windows := le_sup_left
  let η := fun (_ : Fin (N+1)) (_ : D) (j : L.ι) => label997 P (L.b j.1) G₀ L σ false
  rw [← fresh999 L I P levels]
  refine hp K v κ L I X A (alphabet998 L P) θ H ht hθ hH δ hd h hh
    bare windows b hb hbody J f₀ η y₀ e M v₀
    (fun k i => lift1017 I A P σ proj _ (g k i) (hg k i) (hint k i))
    (fun k i => lifts998 I A P G₀ σ (k,i) false)
    (fun k i s => lift1018 I A P σ proj (k.castSucc,ρ k i s) (g k (ρ k i s))
      (τ k i s) (inv k i s) (hg _ _) (hint _ _))
    he hm hv ?_ ?_ (ordinary1019 I A P σ proj bare l h g hg levels) d
  · intro k i
    exact tap1017 I A P σ proj levels windows (g k i) ((hgt k i).trans hb)
  intro k i s
  have he' : clock967 θ S k.castSucc - α ≤ levels (k.castSucc,ρ k i s) := by
    dsimp only [levels,height961]
    rw [Fin.lastCases_castSucc]
    linarith only [(abs_le.mp (hh k (ρ k i s))).1]
  exact tap1018 I A P σ proj (k.castSucc,ρ k i s) (g k (ρ k i s)) (τ k i s) (inv k i s)
    levels he' windows ((hgt _ _).trans hb)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.varying1020
