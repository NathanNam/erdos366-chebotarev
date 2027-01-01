import SK1027End
import SK1028End
import SK1029End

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

theorem signed1030
    (l : Fin (N+1) → D → ℝ) (R r₀ α c C : ℝ)
    (hi : ∀ k : Fin N, Function.Injective (l k.succ))
    (hr : 0 < R) (h₀ : 0 < r₀) (ha : 0 ≤ α) (hc : 0 < c) (hC : 0 ≤ C)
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

    ∀ t : ℝ, t ≤ C*S →
    ∀ δ : Fin (N+1) → D → ℝ, (∀ k i, |δ k i| ≤ α) →
    ∀ h : Fin N → D → ℝ, (∀ k i, |h k i - clock967 t S k.castSucc| ≤ α) →
    let a := clock967 (N:=N) t S
    let T := drop967 (N:=N) t S (S^2)
    let w := coeff962 l δ T
    let levels := fun p : Fin (N+1) × D => height961 h a p.1 p.2
    ∀ (T₀ : L.ι → Type) [∀ j, Finite (T₀ j)] [∀ j, Nonempty (T₀ j)]
      (Γ : ProbeCalculus.Internal.Ctx L.series T₀) (p : ∀ j, T₀ j → X j),
    Γ.Local A p → Γ.At (fun _ => up (t-(N:ℝ)*S-F)) p →
    ∀ (g : Fin N → D → Z → G₀),
    (∀ k i, ∀ᶠ j in L.U, (A j).Typed I (g k i ∘ proj j)) → (∀ k i z, IsIntegral ℤ (g k i z)) →
    (∀ (k : Fin N) i, Γ.At (fun _ => up (clock967 t S k.castSucc - α))
      (fun j z => g k i (proj j (p j z)))) →
    let shift := max t ((N:ℝ)*S + F) - t
    let Δ := Γ.shift (fun _ => up shift)
    let windows := windows1019 I A σ proj ⊥ l (fun k i => h k i + shift) g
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
    (rawBill1009 L.series I (alphabet998 L P) levels Γ.b
      (fun j => (q j).comap (fun z => (p j z.1,z.2))) Γ.A - Γ.price) -
      (Asymptotic.mk L.U (fun j => I.mass * (∑ p : P, log (size995 p.val (L.b j.1))) *
        ∑ k, levels k) +
        ∑ i, toll L I (baseline952 (S^2) (fun k => height961 h a k i) (fun k => T k*l k i))) -
      Δ.eval windows p ≤
      Asymptotic.const L.U (I.mass * (Fintype.card D *
        ((2:ℝ) * ((N+1:ℕ):ℝ) * (4*(4*B)^2/S)) - ∑ k, ∑ i, δ k i/l k i)) := by
  intro F B
  have hf : 0 ≤ F := (margins977 ha hr h₀ (Fintype.card D)).1
  filter_upwards [eventually_ge_atTop (1:ℝ),
    actual1027 l R r₀ α c (C+N+F) hi hr h₀ ha hc horder hl] with
    S hs hp K iK iN v κ L iW iB I X iF iX A Z iZ proj P G₀ iG iCh iA σ t ht δ hd h hh
      a T w levels T₀ tF tX Γ p hlocal hfloor g hg hint hgt shift Δ windows J inst ρ τ inv e M v₀ he hm hv d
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
      Δ.At (fun _ => up (clock967 θ S k.castSucc - α)) (fun j z => g k i (proj j (p j z))) := by
    rw [show clock967 θ S k.castSucc = clock967 t S k.castSucc + (θ-t) from hsame _,
      add_sub_right_comm]
    exact available1029 (t:=θ-t) (hgt k i)
  have hx : Δ.Assigns A p := assign1029 hlocal hfloor (t:=θ-t) (by linarith only [show (N:ℝ)*S + F ≤ θ from hθ])
  have hp' := hp K v κ L I X A Z proj P G₀ σ θ (S^2+(θ-t)) hθ hθ' hH δ hd h' hh'
    T₀ Δ p hx g hg hint htaps J ρ τ inv e M v₀ he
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
  rw [← fresh999 L I P levels,← sub_sub,← drift1028 I (alphabet998 L P) levels Γ _ ht']
  rw [← fresh999 L I P (fun k => levels k + (θ-t)),← sub_sub] at H
  simp only [q, ← Body.comap_shift, Body.sum_shift, Leg.shift_atSite,← up_add]
  exact H

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.signed1030
