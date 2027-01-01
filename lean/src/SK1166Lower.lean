import SK1166Profile
import SK1166Lift
import SK1163Baseline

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
set_option maxHeartbeats 6500000
set_option maxRecDepth 42000
variable {N : ℕ} {S B r : ℝ}
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K}
    {κ : ℝ} {M : ScaledModel v κ} [WindowLaws M] {I : Sector}
    {c : Sensor.Curve N} {p : Sensor.Port N} {l : Fin (N+1) → ℝ}
open WindowPrice.Mux.Schedule.Run

open ProbeCalculus.Internal.Ctx
set_option maxHeartbeats 3800000
set_option maxRecDepth 100000
variable {D : Type} [Fintype D] [DecidableEq D]
    {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
    {X : Type} [Finite X] [Nonempty X]
    {T₀ : M.ι → Type} [∀ j, Finite (T₀ j)] [∀ j, Nonempty (T₀ j)]
    {Γ : ProbeCalculus.Internal.Ctx M.series T₀} {p₀ : ∀ j, T₀ j → X}
    {α θ s : ℝ} (edge : Fin (N+1) → D → ℝ) (h : Fin N → D → ℝ)
    (P : Finset Nat.Primes) (σ : F →+* M.B) (g : Fin N → D → X → F)

theorem lower1166
    (hp : v.resPrime ∈ P) (ha : 0 ≤ α) (hs : 2*(2*(2*α)) < S)
    (ht : (N:ℝ)*S+α ≤ θ+s) (hshift : 0 ≤ s) (hH : θ+S ≤ S^2)
    (hl : ∀ j i, 0 < edge j i) (ho : ∀ i, StrictMono fun j => edge j i)
    (hh : ∀ j i, |h j i - clock967 θ S j.castSucc| ≤ α)
    (hx : (Γ.shift (fun _ => up s)).Assigns (fun _ => Env.atom I X) p₀)
    (hint : ∀ j i z, IsIntegral ℤ (g j i z))
    (hat : ∀ j i, Γ.At (fun _ => up (clock967 θ S j.castSucc - α))
      (fun k z => g j i (p₀ k z)))
    (V : Fin (N+1) → D → M.I → M.B)
    (hV : ∀ j i, ∀ᶠ m in M.u, (M.lab m).av (V j i m) =
      exp (-(drop967 θ S (S^2) j * edge j i/M.b m))) :
    let a := clock967 (N:=N) θ S
    let d := drop967 (N:=N) θ S (S^2)
    let levels := fun k : Fin (N+1) × D => height961 h a k.1 k.2
    let A := fun _ : M.ι => Env.atom I X
    let proj := fun _ : M.ι => (id : X → X)
    let B₀ := fun (k : Fin N) (m : M.I) => Matrix.diagonal (fun i => V k.succ i m)
    let f₀ := fun k i => signal1017 P σ proj (Fin (N+1) × D) (g k i)
    let n₀ := fun k i => letter998 (X:=fun _ => X) P F σ (Fin (N+1) × D) (k,i) false
    let x₀ := fun (k : Fin N) i j z => f₀ k i j z + n₀ k.castSucc i j z
    let z₀ := raw983 x₀ (n₀ (Fin.last N)) B₀
    let q := fun j => ∑ i, (finite991 (M.series.lab j)
      (fun z : T₀ j × (Fin (N+1) × D → alphabet998 M P j) =>
        V 0 i j.1 * z₀ 0 i j (p₀ j z.1,z.2)) (last999 (M.b j.1))).atSite (up (S^2))
    Asymptotic.const M.U (-(pay1166 I N (Fintype.card D) (2*α)/S)) ≤
      (rawBill1009 M.series I (alphabet998 M P) levels Γ.b q Γ.A - Γ.price) -
      (Asymptotic.mk M.U (fun j => I.mass * (∑ p : P, log (size995 p.val (M.b j.1))) *
        ∑ k, levels k) +
        ∑ i, toll M I (baseline952 (S^2) (fun k => height961 h a k i) (fun k => d k*edge k i))) -
      windowValue1033 I A σ proj edge h g Γ p₀ s := by
  intro a d levels A proj B₀ f₀ n₀ x₀ z₀ q
  let cur := fun i => graph1166 (fun k => edge k i)
    (fun k => levels (k,i) + s) (θ+s) S (S^2+s)
  let port := fun i => input1166 (cur i) (θ+s) S α
  have hs' : 0 < S := by linarith only [ha,hs]
  have off (i) (j) : |levels (j,i)+s - clock967 (θ+s) S j| ≤ α := by
    cases j using Fin.lastCases with
    | last =>
      simp only [levels,height961,Fin.lastCases_last,a,clock967]
      rw [show θ - ((Fin.last N).val : ℝ) * S + s - (θ+s-((Fin.last N).val : ℝ)*S) = 0 by ring,abs_zero]
      exact ha
    | cast k =>
      rw [show levels (k.castSucc,i) = h k i by simp only [levels,height961,Fin.lastCases_castSucc]]
      rw [show h k i + s - clock967 (θ+s) S k.castSucc =
        h k i - clock967 θ S k.castSucc by unfold clock967; ring]
      exact hh k i
  have hgood (i) : Margins1166 (cur i) (port i) (fun k => edge k i) S (2*α) :=
    concrete1166 (ho i) (fun k => hl k i) ha hs ht (by linarith only [hH]) (off i)
  have jump (k : Fin (N+1)) : drop967 (θ+s) S (S^2+s) k = d k := by
    cases k using Fin.cases with
    | zero => rw [first967]; dsimp only [d]; rw [first967]; ring
    | succ i => rw [step967]; exact (step967 i).symm
  have ineq (i) (j) : (cur i).level j < (cur i).H := by
    change levels (j,i)+s < S^2+s
    have hu := (abs_le.mp (off i j)).2
    unfold clock967 at hu
    linarith only [hu,hH,ha,hs,mul_nonneg (Nat.cast_nonneg (α:=ℝ) j.val) hs'.le]
  have hd (k) : S ≤ d k := by
    cases k using Fin.cases with
    | zero => dsimp only [d]; rw [first967]; linarith only [hH]
    | succ i => exact (step967 i).ge
  let w := fun k i => d k * edge k i
  have hw (k i) : 0 < w k i := mul_pos (hs'.trans_le (hd k)) (hl k i)
  have eqs (i) : (cur i).slope = tilt1166 (fun k => w k i) := by
    change tilt1166 (fun k => drop967 (θ+s) S (S^2+s) k * edge k i) = tilt1166 (fun k => w k i)
    simp only [jump,w]
  have eq₀ (i) : (cur i).Q = w 0 i := by
    change drop967 (θ+s) S (S^2+s) (0 : Fin (N+1)) * edge 0 i = _
    rw [jump]
  let u := prefix1166 (M:=M) V
  let y := fun j i k (z : X) => M.red k (σ (g j i z))
  have hy (j i) : ∀ᶠ k in M.U, (A k).Typed I (y j i k) :=
    .of_forall fun _ => Env.typed_atom
  let t := fun j : Fin N => clock967 (θ+s) S j.castSucc - α
  have ht₀ (j i) : (Γ.shift (fun _ => up s)).At (fun _ => up (t j))
      (fun k z => y j i k (p₀ k z)) := by
    rw [show t j = clock967 θ S j.castSucc - α + s by dsimp only [t,clock967]; ring]
    exact (available1029 (t:=s) (hat j i)).map (fun k a => M.red k (σ a))
  have hu (i j) : M.Val (u i j) ((cur i).slope j) := by
    rw [eqs i]
    exact prefixScale1166 (M:=M) V w hw hV j i
  have hv (i) : ∀ᶠ m in M.u, (M.lab m).av (V 0 i m) = exp (-((cur i).Q / M.b m)) := by
    rw [eq₀]
    exact hV 0 i
  have hz := liftMix1166 (M:=M) V I P σ g hint (inside1166 (M:=M) V w hw hV)
  have hd₀ := profile1166 cur port edge y u P σ hgood hy hu t (fun _ _ => rfl) hp
    (S^2) s hshift levels (fun _ _ => rfl) (fun _ => rfl) ineq ht₀ hx (V 0) hv (z₀ 0) hz
  have hb (i) : toll M I (cur i).resid = toll M I
      (baseline952 (S^2) (fun k => height961 h a k i) (fun k => d k*edge k i)) := by
    apply priceResidual1163 I M (cur i) (hgood i).cv _ (-s)
    · rw [sub_neg_eq_add]; rfl
    · intro j; rw [sub_neg_eq_add]; rfl
    · intro j
      rw [eq₀,eqs i,tilt1166]
      dsimp only [w]; ring
  have heq : need1166 cur edge y I A =
      windows1019 I A σ proj ⊥ edge (fun k i => h k i+s) g := by
    unfold need1166 windows1019
    rw [bot_sup_eq]
    refine Finset.sup_congr rfl fun j _ => ?_
    have e : (fun i => band1166 (fun k => edge k i) j ((cur i).level j.castSucc)) =
        bands1005 edge (fun k i => h k i+s) j := by
      funext i
      simp only [cur,graph1166,levels,height961,Fin.lastCases_castSucc,bands1005,band1166]
    exact congrArg (demand944 (Cut.full I) A (y j)) e
  have hb' : (∑ i, toll M I (cur i).resid) = ∑ i, toll M I
      (baseline952 (S^2) (fun k => height961 h a k i) (fun k => d k*edge k i)) :=
    Finset.sum_congr rfl (fun i _ => hb i)
  rw [← fresh999 M I P levels,← hb']
  unfold windowValue1033
  rw [← heq]
  exact hd₀


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.lower1166
