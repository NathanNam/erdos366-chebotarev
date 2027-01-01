import SK1020End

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


section sensors1021
open Finset Real Sensor Profile Asymptotic ScaledModel ProbeCalculus.World
attribute [local instance] Cone.costs
variable {K U : Type} [Field K] [NumberField K] {v : FinPlace K} [Fintype U]
    {κ : ℝ} {L : ScaledModel v κ} (I : Sector)
    {X : L.ι → Type} [∀ j, Finite (X j)] [∀ j, Nonempty (X j)]
    (A : ∀ j, Env (X j)) {N : ℕ}
set_option maxHeartbeats 18500000
set_option maxRecDepth 62000


variable (P : Finset Nat.Primes) {F : Type} [Field F]
    (σ : F →+* L.B) {Z : Type} (proj : ∀ j, X j → Z)

variable {D : Type} [Fintype D]
    (bare : Read L.series A) (l : Fin (N+1) → D → ℝ)
    (h : Fin N → D → ℝ) (f : Fin N → D → Z → F)

theorem sensor1021 [WindowLaws L] (hv : ∀ k i, ∀ᶠ j in L.U, (A j).Typed I (f k i ∘ proj j))
    (hl : ∀ k i, 0 < l k i) (b : ∀ j, Body (L.series.lab j) (X j))
    (r : U → ℝ) (H : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (Q : ∀ j, D → Leg (L.series.lab j) (X j × (U → alphabet998 L P j)))
    (integral fee : Asymptotic L.U)
    (hp : (bill989 L.series I (alphabet998 L P) (fun k => r k + t)
        (fun j => (Body.tap (L.series.lab j) 0 id + b j).shift (up t))
        (fun j => ∑ i, (Q j i).atSite (up (H+t))) A - (bare.raise t).cost) -
        (Asymptotic.mk L.U (fun j => I.mass * (∑ p : P, log (size995 p.val (L.b j.1))) *
          ∑ k, (r k+t)) + integral) -
        ((windows1019 I A σ proj (bare.raise t) l (fun k i => h k i+t) f).cost -
          (bare.raise t).cost) ≤ fee) :
    (rawBill1009 L.series I (alphabet998 L P) r (fun j => Body.tap (L.series.lab j) 0 id + b j)
        (fun j => ∑ i, (Q j i).atSite (up H)) A - bare.cost) -
        (Asymptotic.mk L.U (fun j => I.mass * (∑ p : P, log (size995 p.val (L.b j.1))) *
          ∑ k, r k) + integral) -
        ((windows1019 I A σ proj bare l h f).cost - bare.cost) ≤ fee := by
  rw [← fresh999 L I P r]
  refine return1010 L.series I (alphabet998 L P) r
    (fun j => (Body.sep_tap _).add_right (b j)) _ _ _ _ _ _ ht ?_
  rw [raise1019 I A σ proj bare l h f hv hl ht]
  rw [← fresh999 L I P (fun k => r k + t)] at hp
  simp only [Body.sum_shift,Leg.shift_atSite,← up_add]
  exact hp
end sensors1021

open Finset Real Sensor Profile Asymptotic ScaledModel ProbeCalculus.World
attribute [local instance] Cone.costs
variable {D : Type} [Fintype D] {N : ℕ}
set_option maxHeartbeats 30000000
set_option maxRecDepth 74000

theorem signed1021
    (l : Fin (N+1) → D → ℝ) (R r₀ α c C : ℝ)
    (hi : ∀ k : Fin N, Function.Injective (l k.succ))
    (hr : 0 < R) (h₀ : 0 < r₀) (ha : 0 ≤ α) (hc : 0 < c) (hC : 0 ≤ C)
    (horder : ∀ i, StrictMono fun k => l k i) (hl : ∀ k i, 2*r₀ ≤ l k i) :
    let B := width977 α R r₀ (Fintype.card D)
    ∀ᶠ S : ℝ in atTop,
    ∀ (K : Type) [Field K] [NumberField K] (v : FinPlace K) (κ : ℝ)
      (L : ScaledModel v κ) [WindowLaws L] [Bose] (I : Sector) (X : L.ι → Type)
      [∀ j, Finite (X j)] [∀ j, Nonempty (X j)] (A : ∀ j, Env (X j))
      (Z : Type) [Finite Z] (proj : ∀ j, X j → Z),
    ∀ (P : Finset Nat.Primes) (G₀ : Type) [Field G₀] [CharZero G₀] [IsAlgClosed G₀]
    (σ : G₀ →+* L.B),

    ∀ t : ℝ, t ≤ C*S →
    ∀ δ : Fin (N+1) → D → ℝ, (∀ k i, |δ k i| ≤ α) →
    ∀ h : Fin N → D → ℝ, (∀ k i, |h k i - clock967 t S k.castSucc| ≤ α) →
    let a := clock967 (N:=N) t S
    let T := drop967 (N:=N) t S (S^2)
    let w := coeff962 l δ T
    let levels := fun p : Fin (N+1) × D => height961 h a p.1 p.2
    ∀ (bare : Read L.series A) (b : ∀ j, Body (L.series.lab j) (X j)),
    bare.Realizes b →
    ∀ (g : Fin N → D → Z → G₀),
    (∀ k i, ∀ᶠ j in L.U, (A j).Typed I (g k i ∘ proj j)) → (∀ k i z, IsIntegral ℤ (g k i z)) →
    (∀ (k : Fin N) i, Read.tap (up (clock967 t S k.castSucc - α)) (fun j => g k i ∘ proj j) ≤ bare) →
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
    let q := fun j => ∑ i, (finite991 (L.series.lab j) (fun s => v₀ i j.1 * z₀ 0 i j s) (d i j)).atSite (up (S^2))
    (rawBill1009 L.series I (alphabet998 L P) levels (fun j => Body.tap (L.series.lab j) 0 id + b j) q A - bare.cost) -
      (Asymptotic.mk L.U (fun j => I.mass * (∑ p : P, log (size995 p.val (L.b j.1))) *
        ∑ k, levels k) +
        ∑ i, toll L I (baseline952 (S^2) (fun k => height961 h a k i) (fun k => T k*l k i))) -
      (windows.cost - bare.cost) ≤
      Asymptotic.const L.U (I.mass * (Fintype.card D *
        ((2:ℝ) * ((N+1:ℕ):ℝ) * (4*(4*B)^2/S)) - ∑ k, ∑ i, δ k i/l k i)) := by
  intro B
  let F := reserve977 α R r₀ (Fintype.card D)
  have hf : 0 ≤ F := (margins977 ha hr h₀ (Fintype.card D)).1
  filter_upwards [eventually_ge_atTop (1:ℝ),
    varying1020 l R r₀ α c (C+N+F) hi hr h₀ ha hc horder hl] with
    S hs hp K iK iN v κ L iW iB I X iF iX A Z iZ proj P G₀ iG iCh iA σ t ht δ hd h hh
      a T w levels bare b hbody g hg hint hgt windows J inst ρ τ inv e M v₀ he hm hv d
      f₀ y₀ n₀ x₀ z₀ q
  let θ := max t ((N:ℝ)*S + F)
  obtain ⟨ht',hθ,hθ',hH,hsame,hD⟩ := choose1015 hf hC hs ht N
  let h' := fun (k : Fin N) (i : D) => h k i + (θ-t)
  have hh' (k : Fin N) (i : D) : |h' k i - clock967 θ S k.castSucc| ≤ α := by
    rw [show clock967 θ S k.castSucc = clock967 t S k.castSucc + (θ-t) from hsame _]
    dsimp only [h']
    rw [add_sub_add_right_eq_sub]
    exact hh k i
  have htaps (k : Fin N) (i : D) :
      Read.tap (up (clock967 θ S k.castSucc - α)) (fun j => g k i ∘ proj j) ≤ bare.raise (θ-t) := by
    rw [show clock967 θ S k.castSucc = clock967 t S k.castSucc + (θ-t) from hsame _,
      add_sub_right_comm]
    exact taps1015 (hgt k i) ht'
  have hp' := hp K v κ L I X A Z proj P G₀ σ θ (S^2+(θ-t)) hθ hθ' hH δ hd h' hh'
    (bare.raise (θ-t)) _ (raised1011 hbody _) g hg hint htaps J ρ τ inv e M v₀ he
  have hd' : drop967 (N:=N) θ S (S^2+(θ-t)) = T := hD
  dsimp only at hp'
  rw [hd'] at hp'
  have H := hp' hm hv d
  have hb (i : D) : baseline952 (S^2+(θ-t)) (fun k => height961 h' (bed967 θ S F) k i)
      (fun k => T k*l k i) =
      baseline952 (S^2) (fun k => height961 h (clock967 t S) k i) (fun k => T k*l k i) := by
    rw [show S^2+(θ-t)=S^2-t+θ by ring]
    exact invariant980 t θ F S h i _
  dsimp only [h',F] at hb H
  simp only [hb,heights1015] at H
  exact sensor1021 I A P σ proj bare l h g hg (fun k i => lt_of_lt_of_le (by positivity) (hl k i))
    b levels (S^2) ht'
    (fun j i => finite991 (L.series.lab j) (fun s => v₀ i j.1 * z₀ 0 i j s) (d i j))
    _ _ H

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.sensor1021
#print axioms Erdos366.Skeleton.Neutral.signed1021
