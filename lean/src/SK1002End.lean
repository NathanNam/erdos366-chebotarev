import SK1001End
import SK1000End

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

theorem uniformPrice1002
    (l : Fin (N+1) → D → ℝ) (R r₀ α c C : ℝ)
    (hi : ∀ k : Fin N, Function.Injective (l k.succ))
    (hr : 0 < R) (h₀ : 0 < r₀) (ha : 0 ≤ α) (hc : 0 < c)
    (horder : ∀ i, StrictMono fun k => l k i) (hl : ∀ k i, 2*r₀ ≤ l k i) :
    let F := reserve977 α R r₀ (Fintype.card D)
    let B := width977 α R r₀ (Fintype.card D)
    ∀ᶠ S : ℝ in atTop,
    ∀ (K : Type) [Field K] [NumberField K] (v : FinPlace K) (κ : ℝ)
      (L : ScaledModel v κ) [WindowLaws L] [Bose] (I : Sector) (X : L.ι → Type)
      [∀ j, Finite (X j)] [∀ j, Nonempty (X j)] (A : ∀ j, Env (X j)),
    ∀ (Y : L.ι → Type) [∀ j, Finite (Y j)] [∀ j, Nonempty (Y j)],

    ∀ θ H : ℝ, (N:ℝ)*S + F ≤ θ → θ ≤ C*S → S^2 - C*S ≤ H →
    ∀ δ : Fin (N+1) → D → ℝ, (∀ k i, |δ k i| ≤ α) →
    ∀ h : Fin N → D → ℝ, (∀ k i, |h k i - clock967 θ S k.castSucc| ≤ α) →
    let a := bed967 (N:=N) θ S F
    let T := drop967 (N:=N) θ S H
    let w := coeff962 l δ T
    let levels := fun p : Fin (N+1) × D => height961 h a p.1 p.2
    let Z := fun j => X j × ((Fin (N+1) × D) → Y j)
    let E := fun j => (A j).prod (Env.pi (fun _ : Fin (N+1) × D => Env.atom I (Y j)))
    ∀ (bare windows : Read L.series A) (b : ∀ j, Body (L.series.lab j) (X j)),
    bare ≤ windows → bare.Realizes b →
    let base := windows.prod (noise986 L.series I Y levels)
    ∀ (J : Type) [Fintype J]
      (f₀ : Fin N → D → ∀ j, Z j → L.B)
      (η : Fin (N+1) → D → ∀ j, Y j → L.B)
      (y₀ : Fin N → D → J → ∀ j, Z j → L.B)
      (e : Fin N → D → J → L.I → L.B)
      (M : Fin N → L.I → Matrix D D L.B)
      (v₀ : D → L.I → L.B),
    let n₀ := fun (k : Fin (N+1)) (i : D) j (z : Z j) => η k i j (z.2 (k,i))
    let f := fun k i (j : L.ι) z => L.red j (f₀ k i j z)
    let n := fun k i (j : L.ι) z => L.red j (n₀ k i j z)
    let y := fun k i s (j : L.ι) z => L.red j (y₀ k i s j z)
    (∀ k i, lifts982 I E (f₀ k i) (f k i)) →
    (∀ k i, lifts982 I E (n₀ k i) (n k i)) →
    (∀ k i s, lifts982 I E (y₀ k i s) (y k i s)) →
    (∀ k i, ∀ᶠ m in L.u, ∀ s, (L.lab m).av (e k i s m) ≤ exp (-(c*S/L.b m))) →
    (∀ k, ∀ᶠ m in L.u, ∀ t i, (L.lab m).av (M k m t i) ≤
      exp (-(safe936 (w k.succ) R t i/L.b m))) →
    (∀ i, ∀ᶠ m in L.u, (L.lab m).av (v₀ i m) = exp (-(w 0 i/L.b m))) →
    (∀ (k : Fin N) i, Read.tap (up (clock967 θ S k.castSucc - α)) (f k i) ≤ base) →
    (∀ (k : Fin N) i s, Read.tap (up (clock967 θ S k.castSucc - α)) (y k i s) ≤ base) →
    (∀ k, demand944 (Cut.full I) E (f k)
      (fun i => rise 0 (h k i) (Set.Ico (l k.castSucc i) (l k.succ i))) ≤ base) →
    let x₀ := fun k : Fin N => rawInput984 (f₀ k) (n₀ k.castSucc) (e k) (y₀ k)
    let z₀ := raw983 x₀ (n₀ (Fin.last N)) M
    let q := fun j => ∑ i, (Leg.power (L.series.lab j) (fun s => v₀ i j.1 * z₀ 0 i j s)).atSite (up H)
    (bill989 L.series I Y levels b q A - bare.cost) -
      (tapBill986 L.U I Y levels +
        ∑ i, toll L I (baseline952 H (fun k => height961 h a k i) (fun k => T k*l k i))) -
      (windows.cost - bare.cost) ≤
      Asymptotic.const L.U (I.mass * (Fintype.card D *
        ((2:ℝ) * ((N+1:ℕ):ℝ) * (4*(4*B)^2/S)) - ∑ k, ∑ i, δ k i/l k i)) := by
  intro F B
  obtain ⟨hF,hb,hB,hR,hα⟩ := margins977 ha hr h₀ (Fintype.card D)
  have hFB : F ≤ B := (le_add_of_nonneg_right ha).trans hb
  filter_upwards [uniformMixed1001 l R r₀ α c C hi hr h₀ ha hc horder hl,
    scales969 C B hF hFB N,uniform968 l h₀ (hF.trans hFB) hR hl,
    eventually_gt_atTop (0:ℝ)] with S hp hscale hgap hS K iK iN v κ L iW iB I X iF iX A Y iY iN₀ θ H ht hθ hH δ hd h hh a T w
      levels Z E bare windows b hbare hbody base J inst f₀ η y₀ e M v₀ n₀ f n y
      hf hn hy he hm hv hft hyt hwin x₀ z₀ q
  obtain ⟨hhead,hstep,hhead'⟩ := hscale θ H ht hθ hH
  obtain ⟨hw₀,hw,_⟩ := hgap.2 δ (fun k i => (hd k i).trans hα) θ H hstep hhead'
  have hpos : 0 < H := (add_pos_of_nonneg_of_pos
    ((add_nonneg (mul_nonneg (by positivity) hS.le) hF).trans ht) hS).trans_le hstep
  have hw' (i) : 0 < w 0 i := (mul_pos hpos h₀).trans_le (hw₀ i)
  have hab : ∀ k, 0 ≤ a k := (margins967 hF hS.le ht hstep).1
  have hlevels (p) : 0 ≤ levels p := by
    rcases p with ⟨k,i⟩
    dsimp only [levels,height961]
    cases k using Fin.lastCases with
    | last => rw [Fin.lastCases_last]; exact hab _
    | cast k =>
      rw [Fin.lastCases_castSucc]
      have hv' : a k.castSucc + R * Fintype.card D / r₀ =
          clock967 θ S k.castSucc - α := level977 k _
      have he' := (add_nonneg (hab k.castSucc)
        (show 0 ≤ R * Fintype.card D / r₀ by positivity)).trans hv'.le
      linarith only [he',(abs_le.mp (hh k i)).1]
  have hnt (k i) : Read.tap (up (height961 h a k i)) (n k i) ≤ base :=
    productTap989 L.series I Y levels windows (k,i) (fun j v => L.red j (η k i j v))
  have hub := hp K v κ L I Z E θ H ht hθ hH δ hd h hh J base f n y e
    (fun k i => type990 I E (hf k i)) (fun k i => type990 I E (hn k i))
    (fun k i s => type990 I E (hy k i s)) he hft hnt hyt hwin M hm
  have hq := power985 I E f₀ n₀ y₀ f n y hf hn hy e M w H hr (mul_pos hc hS) hw' hw he hm v₀ hv
  exact cost989 L.series I Y levels hlevels bare windows hbare _ hbody hq _ _ hub

theorem uniformFinite1002
    (l : Fin (N+1) → D → ℝ) (R r₀ α c C : ℝ)
    (hi : ∀ k : Fin N, Function.Injective (l k.succ))
    (hr : 0 < R) (h₀ : 0 < r₀) (ha : 0 ≤ α) (hc : 0 < c)
    (horder : ∀ i, StrictMono fun k => l k i) (hl : ∀ k i, 2*r₀ ≤ l k i) :
    let F := reserve977 α R r₀ (Fintype.card D)
    let B := width977 α R r₀ (Fintype.card D)
    ∀ᶠ S : ℝ in atTop,
    ∀ (K : Type) [Field K] [NumberField K] (v : FinPlace K) (κ : ℝ)
      (L : ScaledModel v κ) [WindowLaws L] [Bose] (I : Sector) (X : L.ι → Type)
      [∀ j, Finite (X j)] [∀ j, Nonempty (X j)] (A : ∀ j, Env (X j)),
    ∀ (Y : L.ι → Type) [∀ j, Finite (Y j)] [∀ j, Nonempty (Y j)],

    ∀ θ H : ℝ, (N:ℝ)*S + F ≤ θ → θ ≤ C*S → S^2 - C*S ≤ H →
    ∀ δ : Fin (N+1) → D → ℝ, (∀ k i, |δ k i| ≤ α) →
    ∀ h : Fin N → D → ℝ, (∀ k i, |h k i - clock967 θ S k.castSucc| ≤ α) →
    let a := bed967 (N:=N) θ S F
    let T := drop967 (N:=N) θ S H
    let w := coeff962 l δ T
    let levels := fun p : Fin (N+1) × D => height961 h a p.1 p.2
    let Z := fun j => X j × ((Fin (N+1) × D) → Y j)
    let E := fun j => (A j).prod (Env.pi (fun _ : Fin (N+1) × D => Env.atom I (Y j)))
    ∀ (bare windows : Read L.series A) (b : ∀ j, Body (L.series.lab j) (X j)),
    bare ≤ windows → bare.Realizes b →
    let base := windows.prod (noise986 L.series I Y levels)
    ∀ (J : Type) [Fintype J]
      (f₀ : Fin N → D → ∀ j, Z j → L.B)
      (η : Fin (N+1) → D → ∀ j, Y j → L.B)
      (y₀ : Fin N → D → J → ∀ j, Z j → L.B)
      (e : Fin N → D → J → L.I → L.B)
      (M : Fin N → L.I → Matrix D D L.B)
      (v₀ : D → L.I → L.B),
    let n₀ := fun (k : Fin (N+1)) (i : D) j (z : Z j) => η k i j (z.2 (k,i))
    let f := fun k i (j : L.ι) z => L.red j (f₀ k i j z)
    let n := fun k i (j : L.ι) z => L.red j (n₀ k i j z)
    let y := fun k i s (j : L.ι) z => L.red j (y₀ k i s j z)
    (∀ k i, lifts982 I E (f₀ k i) (f k i)) →
    (∀ k i, lifts982 I E (n₀ k i) (n k i)) →
    (∀ k i s, lifts982 I E (y₀ k i s) (y k i s)) →
    (∀ k i, ∀ᶠ m in L.u, ∀ s, (L.lab m).av (e k i s m) ≤ exp (-(c*S/L.b m))) →
    (∀ k, ∀ᶠ m in L.u, ∀ t i, (L.lab m).av (M k m t i) ≤
      exp (-(safe936 (w k.succ) R t i/L.b m))) →
    (∀ i, ∀ᶠ m in L.u, (L.lab m).av (v₀ i m) = exp (-(w 0 i/L.b m))) →
    (∀ (k : Fin N) i, Read.tap (up (clock967 θ S k.castSucc - α)) (f k i) ≤ base) →
    (∀ (k : Fin N) i s, Read.tap (up (clock967 θ S k.castSucc - α)) (y k i s) ≤ base) →
    (∀ k, demand944 (Cut.full I) E (f k)
      (fun i => rise 0 (h k i) (Set.Ico (l k.castSucc i) (l k.succ i))) ≤ base) →
    ∀ d : D → L.ι → ℕ,
    let x₀ := fun k : Fin N => rawInput984 (f₀ k) (n₀ k.castSucc) (e k) (y₀ k)
    let z₀ := raw983 x₀ (n₀ (Fin.last N)) M
    let q := fun j => ∑ i, (finite991 (L.series.lab j) (fun s => v₀ i j.1 * z₀ 0 i j s) (d i j)).atSite (up H)
    (bill989 L.series I Y levels b q A - bare.cost) -
      (tapBill986 L.U I Y levels +
        ∑ i, toll L I (baseline952 H (fun k => height961 h a k i) (fun k => T k*l k i))) -
      (windows.cost - bare.cost) ≤
      Asymptotic.const L.U (I.mass * (Fintype.card D *
        ((2:ℝ) * ((N+1:ℕ):ℝ) * (4*(4*B)^2/S)) - ∑ k, ∑ i, δ k i/l k i)) := by
  intro F B
  obtain ⟨hF,hb,hB,hR,hα⟩ := margins977 ha hr h₀ (Fintype.card D)
  have hFB : F ≤ B := (le_add_of_nonneg_right ha).trans hb
  filter_upwards [uniformPrice1002 l R r₀ α c C hi hr h₀ ha hc horder hl,
    scales969 C B hF hFB N,uniform968 l h₀ (hF.trans hFB) hR hl,
    eventually_gt_atTop (0:ℝ)] with S hp hscale hgap hS K iK iN v κ L iW iB I X iF iX A Y iY iN₀ θ H ht hθ hH δ hd h hh a T w
      levels Z E bare windows b hbare hbody base J inst f₀ η y₀ e M v₀ n₀ f n y
      hf hn hy he hm hv hft hyt hwin d x₀ z₀ q
  obtain ⟨hhead,hstep,hhead'⟩ := hscale θ H ht hθ hH
  obtain ⟨hw₀,hw,_⟩ := hgap.2 δ (fun k i => (hd k i).trans hα) θ H hstep hhead'
  have hpos : 0 < H := (add_pos_of_nonneg_of_pos
    ((add_nonneg (mul_nonneg (by positivity) hS.le) hF).trans ht) hS).trans_le hstep
  have hw' (i) : 0 < w 0 i := (mul_pos hpos h₀).trans_le (hw₀ i)
  have hi' := integral993 I E f₀ n₀ y₀ f n y hf hn hy e M w hr (mul_pos hc hS)
    hw' hw he hm v₀ hv
  have hcost := truncated992 L.series I Y levels b (A:=A)
    (fun i j s => v₀ i j.1 * z₀ 0 i j s) H d hi'
  have hb' := hp K v κ L I X A Y θ H ht hθ hH δ hd h hh bare windows b hbare hbody J f₀ η y₀ e M v₀
    hf hn hy he hm hv hft hyt hwin
  exact le_trans (sub_le_sub (sub_le_sub (sub_le_sub hcost le_rfl) le_rfl) le_rfl) hb'

theorem uniformSource1002
    (l : Fin (N+1) → D → ℝ) (R r₀ α c C : ℝ)
    (hi : ∀ k : Fin N, Function.Injective (l k.succ))
    (hr : 0 < R) (h₀ : 0 < r₀) (ha : 0 ≤ α) (hc : 0 < c)
    (horder : ∀ i, StrictMono fun k => l k i) (hl : ∀ k i, 2*r₀ ≤ l k i) :
    let F := reserve977 α R r₀ (Fintype.card D)
    let B := width977 α R r₀ (Fintype.card D)
    ∀ᶠ S : ℝ in atTop,
    ∀ (K : Type) [Field K] [NumberField K] (v : FinPlace K) (κ : ℝ)
      (L : ScaledModel v κ) [WindowLaws L] [Bose] (I : Sector) (X : L.ι → Type)
      [∀ j, Finite (X j)] [∀ j, Nonempty (X j)] (A : ∀ j, Env (X j)),
    ∀ (P : Finset Nat.Primes) (G₀ : Type) [Field G₀] [CharZero G₀] [IsAlgClosed G₀]
    (σ : G₀ →+* L.B),

    ∀ θ H : ℝ, (N:ℝ)*S + F ≤ θ → θ ≤ C*S → S^2 - C*S ≤ H →
    ∀ δ : Fin (N+1) → D → ℝ, (∀ k i, |δ k i| ≤ α) →
    ∀ h : Fin N → D → ℝ, (∀ k i, |h k i - clock967 θ S k.castSucc| ≤ α) →
    let a := bed967 (N:=N) θ S F
    let T := drop967 (N:=N) θ S H
    let w := coeff962 l δ T
    let levels := fun p : Fin (N+1) × D => height961 h a p.1 p.2
    let Z := fun j => X j × ((Fin (N+1) × D) → (alphabet998 L P) j)
    let E := fun j => (A j).prod (Env.pi (fun _ : Fin (N+1) × D => Env.atom I ((alphabet998 L P) j)))
    ∀ (bare windows : Read L.series A) (b : ∀ j, Body (L.series.lab j) (X j)),
    bare ≤ windows → bare.Realizes b →
    let base := windows.prod (noise986 L.series I (alphabet998 L P) levels)
    ∀ (J : Type) [Fintype J]
      (f₀ : Fin N → D → ∀ j, Z j → L.B)
      (y₀ : Fin N → D → J → ∀ j, Z j → L.B)
      (e : Fin N → D → J → L.I → L.B)
      (M : Fin N → L.I → Matrix D D L.B)
      (v₀ : D → L.I → L.B),
    let η := fun (_ : Fin (N+1)) (_ : D) (j : L.ι) => label997 P (L.b j.1) G₀ L σ false
    let n₀ := fun (k : Fin (N+1)) (i : D) j (z : Z j) => η k i j (z.2 (k,i))
    let f := fun k i (j : L.ι) z => L.red j (f₀ k i j z)
    let y := fun k i s (j : L.ι) z => L.red j (y₀ k i s j z)
    (∀ k i, lifts982 I E (f₀ k i) (f k i)) →
    (∀ k i s, lifts982 I E (y₀ k i s) (y k i s)) →
    (∀ k i, ∀ᶠ m in L.u, ∀ s, (L.lab m).av (e k i s m) ≤ exp (-(c*S/L.b m))) →
    (∀ k, ∀ᶠ m in L.u, ∀ t i, (L.lab m).av (M k m t i) ≤
      exp (-(safe936 (w k.succ) R t i/L.b m))) →
    (∀ i, ∀ᶠ m in L.u, (L.lab m).av (v₀ i m) = exp (-(w 0 i/L.b m))) →
    (∀ (k : Fin N) i, Read.tap (up (clock967 θ S k.castSucc - α)) (f k i) ≤ base) →
    (∀ (k : Fin N) i s, Read.tap (up (clock967 θ S k.castSucc - α)) (y k i s) ≤ base) →
    (∀ k, demand944 (Cut.full I) E (f k)
      (fun i => rise 0 (h k i) (Set.Ico (l k.castSucc i) (l k.succ i))) ≤ base) →
    let x₀ := fun k : Fin N => rawInput984 (f₀ k) (n₀ k.castSucc) (e k) (y₀ k)
    let z₀ := raw983 x₀ (n₀ (Fin.last N)) M
    let q := fun j => ∑ i, (finite991 (L.series.lab j) (fun s => v₀ i j.1 * z₀ 0 i j s) (last999 (L.b j.1))).atSite (up H)
    (bill989 L.series I (alphabet998 L P) levels b q A - bare.cost) -
      (Asymptotic.mk L.U (fun j => I.mass * (∑ p : P, log (size995 p.val (L.b j.1))) *
        ∑ k, levels k) +
        ∑ i, toll L I (baseline952 H (fun k => height961 h a k i) (fun k => T k*l k i))) -
      (windows.cost - bare.cost) ≤
      Asymptotic.const L.U (I.mass * (Fintype.card D *
        ((2:ℝ) * ((N+1:ℕ):ℝ) * (4*(4*B)^2/S)) - ∑ k, ∑ i, δ k i/l k i)) := by
  intro F B
  filter_upwards [uniformFinite1002 l R r₀ α c C hi hr h₀ ha hc horder hl] with
    S hp K iK iN v κ L iW iB I X iF iX A P G₀ iG iCh iA σ θ H ht hθ hH δ hd h hh a T w levels Z E bare windows b hbare hbody base
    J inst f₀ y₀ e M v₀ η n₀ f y hf hy he hm hv hft hyt hwin x₀ z₀ q
  have hn (k : Fin (N+1)) (i : D) : lifts982 (L:=L) I E (n₀ k i) (fun j z => L.red j (n₀ k i j z)) :=
    lifts998 I A P G₀ σ (k,i) false
  have hg := hp K v κ L I X A (alphabet998 L P) θ H ht hθ hH δ hd h hh bare windows b hbare hbody J f₀ η y₀ e M v₀
    hf hn hy he hm hv hft hyt hwin (fun _ j => last999 (L.b j.1))
  rw [← fresh999 L I P levels]
  exact hg

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.uniformPrice1002
#print axioms Erdos366.Skeleton.Neutral.uniformFinite1002
#print axioms Erdos366.Skeleton.Neutral.uniformSource1002
