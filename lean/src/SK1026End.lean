import SK1025End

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


section ambientCutoff
open Finset Real Sensor Profile Asymptotic ScaledModel
attribute [local instance] Cone.costs
open ProbeCalculus.Internal.Ctx
variable {ι : Type} {u : Ultrafilter ι} {C : Series u}
    {X T : ι → Type} [∀ j, Finite (X j)] [∀ j, Nonempty (X j)]
    [∀ j, Finite (T j)] [∀ j, Nonempty (T j)]
    {A : ∀ j, Env (X j)} {Γ : ProbeCalculus.Internal.Ctx C T} {p : ∀ j, T j → X j}
set_option maxHeartbeats 10200000
set_option maxRecDepth 47000

variable {U : Type} [Fintype U] (I : Sector)
    (Y : ι → Type) [∀ j, Finite (Y j)] [∀ j, Nonempty (Y j)] (h : U → ℝ)

omit [∀ j, Nonempty (X j)] in
theorem truncate1026 {D : Type} [Fintype D]
    (Γ : ProbeCalculus.Internal.Ctx C T) (p : ∀ j, T j → X j)
    (f : D → ∀ j, X j × (U → Y j) → (C.lab j).K)
    (H : ℝ) (d : D → ι → ℕ)
    (he : ∀ᶠ j in u, ∀ i z, (C.lab j).av (f i j z) ≤ 1) :
    rawBill1009 C I Y h Γ.b (fun j => (∑ i, (finite991 (C.lab j)
      (f i j) (d i j)).atSite (up H)).comap (fun z => (p j z.1,z.2))) Γ.A ≤
    rawBill1009 C I Y h Γ.b (fun j => (∑ i, (Leg.power (C.lab j)
      (f i j)).atSite (up H)).comap (fun z => (p j z.1,z.2))) Γ.A := by
  unfold rawBill1009
  apply Asymptotic.mk_mono
  filter_upwards [Γ.sep,he] with j hj h'
  have e := total991 (C.lab j) (fun i => f i j) (fun i => d i j) H h'
  exact Costs.cost_mono _ (sep1008 h hj _) (sep1008 h hj _)
    (add_le_add le_rfl (Body.comap_mono e _))

end ambientCutoff

open Finset Real Sensor Profile Asymptotic ScaledModel ProbeCalculus.World
attribute [local instance] Cone.costs
variable {D : Type} [Fintype D] {N : ℕ}
set_option maxHeartbeats 30000000
set_option maxRecDepth 74000

theorem finite1026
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
    ∀ (T₀ : L.ι → Type) [∀ j, Finite (T₀ j)] [∀ j, Nonempty (T₀ j)]
      (Γ : ProbeCalculus.Internal.Ctx L.series T₀)
      (p : ∀ j, T₀ j → X j) (windows : Read L.series A),
    Γ.Assigns A p →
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
    (rawBill1009 L.series I Y levels Γ.b
      (fun j => (q j).comap (fun z => (p j z.1,z.2))) Γ.A - Γ.price) -
      (tapBill986 L.U I Y levels +
        ∑ i, toll L I (baseline952 H (fun k => height961 h a k i) (fun k => T k*l k i))) -
      Γ.eval windows p ≤
      Asymptotic.const L.U (I.mass * (Fintype.card D *
        ((2:ℝ) * ((N+1:ℕ):ℝ) * (4*(4*B)^2/S)) - ∑ k, ∑ i, δ k i/l k i)) := by
  intro F B
  obtain ⟨hF,hb,hB,hR,hα⟩ := margins977 ha hr h₀ (Fintype.card D)
  have hFB : F ≤ B := (le_add_of_nonneg_right ha).trans hb
  filter_upwards [ambient1025 l R r₀ α c C hi hr h₀ ha hc horder hl,
    scales969 C B hF hFB N,uniform968 l h₀ (hF.trans hFB) hR hl,
    eventually_gt_atTop (0:ℝ)] with S hp hscale hgap hS K iK iN v κ L iW iB I X iF iX A Y iY iN₀ θ H ht hθ hH δ hd h hh a T w
      levels Z E T₀ tF tX Γ p windows hassign base J inst f₀ η y₀ e M v₀ n₀ f n y
      hf hn hy he hm hv hft hyt hwin d x₀ z₀ q
  obtain ⟨hhead,hstep,hhead'⟩ := hscale θ H ht hθ hH
  obtain ⟨hw₀,hw,_⟩ := hgap.2 δ (fun k i => (hd k i).trans hα) θ H hstep hhead'
  have hpos : 0 < H := (add_pos_of_nonneg_of_pos
    ((add_nonneg (mul_nonneg (by positivity) hS.le) hF).trans ht) hS).trans_le hstep
  have hw' (i) : 0 < w 0 i := (mul_pos hpos h₀).trans_le (hw₀ i)
  have hi' := integral993 I E f₀ n₀ y₀ f n y hf hn hy e M w hr (mul_pos hc hS)
    hw' hw he hm v₀ hv
  have hcost := truncate1026 I Y levels Γ p
    (fun i j s => v₀ i j.1 * z₀ 0 i j s) H d hi'
  have hb' := hp K v κ L I X A Y θ H ht hθ hH δ hd h hh T₀ Γ p windows hassign J f₀ η y₀ e M v₀
    hf hn hy he hm hv hft hyt hwin
  exact le_trans (sub_le_sub (sub_le_sub (sub_le_sub hcost le_rfl) le_rfl) le_rfl) hb'



end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.truncate1026
#print axioms Erdos366.Skeleton.Neutral.finite1026
