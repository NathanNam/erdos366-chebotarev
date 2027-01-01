import SK1071End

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


section
open Matrix Real Finset Sensor Profile ScaledModel Erdos366.Chain
variable {K D R I : Type} [Field K] [NumberField K] {v : FinPlace K}
    [Fintype D] [DecidableEq D] [CommRing R]
    {κ : ℝ} {L : ScaledModel v κ}
    {X : L.ι → Type} {N : ℕ} {ps : Program I D R}
    (f : R →+* L.B) (z : L.I → I → L.B) (t : L.I → L.B)
    (x y : Fin N → D → ∀ j, X j → L.B)
    (u : D → ∀ j, X j → L.B)
set_option maxHeartbeats 1300000
set_option maxRecDepth 44000

open Real Finset Sensor Profile Erdos366.Chain
variable
    {bs : List (Link I D)} {e : D → I}
    (hb : Function.Bijective (Erdos366.Affine.label bs e))
set_option maxHeartbeats 1100000
set_option maxRecDepth 33000

open Matrix MvPolynomial Gauss OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
variable {F : Type} [Field F] [CharZero F]
    [Algebra.IsAlgebraic ℚ F] {ι : K →+* F} {S : Gauss.System ι}
    (Z : Gauss.Zoom S) (p : FinPlace K)
local notation "f₀" => S.arena.emb.comp ι
variable {ρ : I → ℝ} {T : Matrix D D ℂ} {φ : K →+* ℂ} {a : ℝ}


variable [IsAlgClosed F]
theorem contains1072 (u₀ : ℝ) {G : ℝ} (hg : 2*(max 0 u₀+1) < G)
    (l w : Fin (bs.length+1) → D → ℝ)
    (hl : ∀ j : Fin bs.length, (bs.get j).l = l j.succ)
    (hw : ∀ k i, G ≤ w k i)
    (ho : ∀ k i j, l k i < l k j → w k i + G ≤ w k j)
    {ν : Z.I → Type} [∀ j, Finite (ν j)]
    (slots : ∀ j, Option I → ν j) (prices : ∀ j, ν j → ℝ)
    (match₀ : ∀ j i, prices j (slots j i) = weight1056 hb Z w u₀ j i)
    (B : Matrix D D K) (r : D → MvPolynomial I K)
    (hB : Erdos366.Head.ordered (l 0) B) (hr : ∀ i, constantCoeff (r i) = 0) :
    let L₀ := Z.coldLab p
    let z₀ : L₀.I → I → L₀.B := fun j => draw1055 Z slots prices j ∘ some
    let t₀ : L₀.I → L₀.B := fun j => draw1055 Z slots prices j none
    ∀ (X₀ : L₀.ι → Type) (x₀ y₀ : Fin N → D → ∀ j, X₀ j → L₀.B)
      (n₀ : D → ∀ j, X₀ j → L₀.B) (qs : Program I D K)
      (d : D → L₀.ι → ℕ) (site : Plane),
    let out := result1058 (L:=L₀) (X:=X₀) (ps:=qs) f₀ z₀ t₀ x₀ y₀ n₀
    let new := corrected1065 (L:=L₀) (X:=X₀) (ps:=qs) f₀ z₀ t₀ x₀ y₀ n₀ e B r
    ∀ᶠ m in L₀.u, ∀ a : LocalModel.ι L₀.B,
    let j : L₀.ι := (m,a)
    ∑ i, (finite991 (L₀.series.lab j) (new i j) (d i j)).atSite site ≤
    ∑ i, (finite991 (L₀.series.lab j) (fun s => z₀ m (e i) * out i j s) (∑ k, d k j)).atSite site := by
  intro L₀ z₀ t₀ X₀ x₀ y₀ n₀ qs d site out new
  filter_upwards [head1071 hb Z p u₀ hg l w hl hw ho slots prices match₀ B r hB hr] with m hm a j
  obtain ⟨T,b,hT,hu,he⟩ := hm
  exact affine1062 (L₀.series.lab j) T b hT hu (fun i s => z₀ m (e i) * out i j s)
    (fun i => new i j) (fun s => he (backward1057 fun k q => x₀ k q j s)
      (backward1057 fun k q => y₀ k q j s) (fun q => n₀ q j s) qs)
    (fun i => d i j) site
end

open Finset Real Sensor Profile Asymptotic ScaledModel ProbeCalculus.World
attribute [local instance] Cone.costs
open Erdos366.Chain Gauss
attribute [local instance] OAI.NumberTheory.Beal.bose
variable {D H : Type} [Fintype D] [DecidableEq D] [Fintype H]
    {bs : List (Link H D)} {e : D → H}
set_option maxHeartbeats 2400000
set_option maxRecDepth 71000

theorem priced1072 (hb : Function.Bijective (Erdos366.Affine.label bs e))
    (l : Fin (bs.length+1) → D → ℝ) (u r₀ α C : ℝ)
    (hlink : ∀ k : Fin bs.length, (bs.get k).l = l k.succ)
    (hi : ∀ k : Fin bs.length, Function.Injective (l k.succ))
    (h₀ : 0 < r₀) (ha : 0 ≤ α) (hC : 0 ≤ C)
    (horder : ∀ i, StrictMono fun k => l k i) (hl : ∀ k i, 2*r₀ ≤ l k i) :
    let R := max 0 u + 1
    let F := reserve977 α R r₀ (Fintype.card D)
    let B := width977 α R r₀ (Fintype.card D)
    ∀ᶠ S : ℝ in atTop,
    ∀ (K G₀ : Type) [Field K] [NumberField K] [Field G₀] [CharZero G₀]
      [Algebra.IsAlgebraic ℚ G₀] [IsAlgClosed G₀] (ι : K →+* G₀)
      (S₀ : Gauss.System ι) (Z : Gauss.Zoom S₀) (v : FinPlace K)
      (radii : H → ℝ) (T₁ : Matrix D D ℂ) (φ : K →+* ℂ) (a₁ : ℝ) (ps : Program H D K),
      Prepared radii T₁ φ a₁ bs ps →
    let L := Z.coldLab v
    let σ : G₀ →+* L.B := S₀.arena.emb
    ∀ (I : Sector) (V : Type) [Finite V] [Nonempty V] (P : Finset Nat.Primes) (τ : G₀ →+* G₀),
    ∀ t : ℝ, t ≤ C*S →
    ∀ δ : Fin (bs.length+1) → D → ℝ, (∀ k i, |δ k i| ≤ α) →
    ∀ h : Fin bs.length → D → ℝ, (∀ k i, |h k i - clock967 t S k.castSucc| ≤ α) →
    let a := clock967 (N:=bs.length) t S
    let T := drop967 (N:=bs.length) t S (S^2)
    let w := coeff962 l δ T
    let levels := fun p : Fin (bs.length+1) × D => height961 h a p.1 p.2
    ∀ (T₀ : L.ι → Type) [∀ j, Finite (T₀ j)] [∀ j, Nonempty (T₀ j)]
      (Γ : ProbeCalculus.Internal.Ctx L.series T₀) (v₁ : ∀ j, T₀ j → V)
      (data : Fin bs.length → D → V → G₀),
    (∀ k i, Γ.Typed I (fun j z => data k i (v₁ j z))) →
    (∀ k i v', IsIntegral ℤ (data k i v')) →
    (∀ (k : Fin bs.length) i, Γ.At (fun _ => up (clock967 t S k.castSucc - α))
      (fun j z => data k i (v₁ j z))) →
    let X : L.ι → Type := fun _ => values1035 data
    let A := fun _ : L.ι => Env.atom I (values1035 data)
    let p := actual1035 data v₁
    let g := fun (k : Fin bs.length) (i : D) (v' : values1035 data) => v'.val (k,i)
    let proj := fun _ : L.ι => (id : values1035 data → values1035 data)
    let shift := max t ((bs.length:ℝ)*S + F) - t
    ∀ d : D → L.ι → ℕ,
    ∀ (ν : Z.I → Type) [∀ j, Finite (ν j)]
      (slots : ∀ j, Option H → ν j) (prices : ∀ j, ν j → ℝ),
    (∀ j i, prices j (slots j i) = weight1056 hb Z w u j i) →
    let z : L.I → H → L.B := fun j => draw1055 Z slots prices j ∘ some
    let m₀ : L.I → L.B := fun j => draw1055 Z slots prices j none
    let n₀ := fun i => letter998 (X:=X) P G₀ σ (Fin (bs.length+1) × D) (Fin.last bs.length,i) false
    let direct := fun (k : Fin bs.length) i => component1018 P σ proj (k.castSucc,i) (g k i) (RingHom.id G₀) false
    let other := fun (k : Fin bs.length) i => component1018 P σ proj (k.castSucc,i) (g k i) τ true
    let out := result1058 (ps:=ps) (σ.comp ι) z m₀ direct other n₀
    let q := fun j => ∑ i, (finite991 (L.series.lab j) (fun s => z j.1 (e i) * out i j s) (d i j)).atSite (up (S^2))
    let Q := fun j => (q j).comap (fun z : T₀ j × (Fin (bs.length+1) × D → alphabet998 L P j) => (p j z.1,z.2))
    let r := fun i => baseline952 (S^2) (fun k => height961 h a k i) (fun k => T k*l k i)
    let E := I.mass * (Fintype.card D *
        ((2:ℝ) * ((bs.length+1:ℕ):ℝ) * (4*(4*B)^2/S)) - ∑ k, ∑ i, δ k i/l k i)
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
  intro R F B
  have hr : 0 < R := by unfold R; positivity
  have hpos (k : Fin (bs.length+1)) (i : D) : 0 < l k i := (by positivity : 0 < 2*r₀).trans_le (hl k i)
  obtain ⟨γ,hspread,hγ⟩ := ((spread1051 l C α hpos).and
    (self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ)))).exists
  have hγ' : 0 < γ := hγ
  filter_upwards [hspread,eventually_gt_atTop (2*R/γ),
    perturbed1050 l R r₀ α (γ/2) C hi hr h₀ ha (by positivity) hC horder hl] with
    S hs hS hp K G₀ iK iN iG iCh iAl iCl ι S₀ Z v radii T₁ φ a₁ ps hprep L σ I V iV nV P τ
      t ht δ hd h hh a T w levels T₀ tF tX Γ v₁ data hg hint hat X A p g proj shift d ν hν slots prices match₀ z m₀ n₀ direct other
  have hgap : 2*R < γ*S := by rw [mul_comm γ]; exact (div_lt_iff₀ hγ').mp hS
  obtain ⟨hw,ho⟩ := hs t ht δ hd
  obtain ⟨hfeed,hmix,hhead⟩ := chain1071 hb Z v u hgap l w hlink hw ho slots prices match₀ hprep
  rw [show γ*S/2 = γ/2*S by ring] at hfeed
  let len₀ := length1054 hprep
  let f₁ := σ.comp ι
  have hout := actual1059 (L:=L) (X:=X) f₁ z m₀ len₀ P σ proj g τ
  dsimp only at hout
  dsimp only
  rw [← hout]
  exact hp K v 0 L I V P G₀ σ t ht δ hd h hh T₀ Γ v₁ data hg hint hat
    (D ⊕ D) (fun _ _ => target1059) (fun _ _ => action1059 τ) (fun _ _ => invert1059)
    (fun k i s m => feeds1053 f₁ (z m) (m₀ m) len₀ k i s)
    (fun k m => mix1053 f₁ (z m) (m₀ m) len₀ k)
    (fun i m => z m (e i)) hfeed hmix hhead d

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.contains1072
#print axioms Erdos366.Skeleton.Neutral.priced1072
