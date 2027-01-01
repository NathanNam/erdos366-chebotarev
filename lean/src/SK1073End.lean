import SK1072End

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
open Erdos366.Chain Gauss
attribute [local instance] OAI.NumberTheory.Beal.bose
variable {D H : Type} [Fintype D] [DecidableEq D] [Fintype H]
    {bs : List (Link H D)} {e : D → H}
set_option maxHeartbeats 2400000
set_option maxRecDepth 71000

theorem corrected1073 (hb : Function.Bijective (Erdos366.Affine.label bs e))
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
    ∀ (J : Matrix D D K) (r₁ : D → MvPolynomial H K), Erdos366.Head.ordered (l 0) J →
    (∀ i, MvPolynomial.constantCoeff (r₁ i) = 0) →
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
    let out := corrected1065 (ps:=ps) (σ.comp ι) z m₀ direct other n₀ e J r₁
    let q := fun j => ∑ i, (finite991 (L.series.lab j) (out i j) (d i j)).atSite (up (S^2))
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
  have hpos (k : Fin (bs.length+1)) (i : D) : 0 < l k i := (by positivity : 0 < 2*r₀).trans_le (hl k i)
  obtain ⟨γ,hspread,hγ⟩ := ((spread1051 l C α hpos).and
    (self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ)))).exists
  have hγ' : 0 < γ := hγ
  filter_upwards [hspread,eventually_gt_atTop (2*R/γ),
    priced1072 hb l u r₀ α C hlink hi h₀ ha hC horder hl] with
    S hs hS hp K G₀ iK iN iG iCh iAl iCl ι S₀ Z v radii T₁ φ a₁ ps hprep J r₁ hJ hr₁ L σ I V iV nV P τ
      t ht δ hd h hh a T w levels T₀ tF tX Γ v₁ data hg hint hat X A p g proj shift d ν hν slots prices match₀ z m₀ n₀ direct other out q Q r E extra
  have hgap : 2*R < γ*S := by rw [mul_comm γ]; exact (div_lt_iff₀ hγ').mp hS
  obtain ⟨hw,ho⟩ := hs t ht δ hd
  let Y := fun j : L.ι => X j × (Fin (bs.length+1) × D → alphabet998 L P j)
  let original := result1058 (ps:=ps) (σ.comp ι) z m₀ direct other n₀
  let top := fun j => ∑ i, (finite991 (L.series.lab j)
    (fun s => z j.1 (e i) * original i j s) (∑ k, d k j)).atSite (up (S^2))
  let Q' := fun j => (top j).comap (fun z : T₀ j × (Fin (bs.length+1) × D → alphabet998 L P j) => (p j z.1,z.2))
  have hq := contains1072 hb Z v u hgap l w hlink hw ho slots prices match₀ J r₁ hJ hr₁ Y direct other n₀ ps d (up (S^2))
  have H₀ := hp K G₀ ι S₀ Z v radii T₁ φ a₁ ps hprep I V P τ t ht δ hd h hh T₀ Γ v₁ data hg hint hat
    (fun _ j => ∑ k, d k j) ν slots prices match₀
  refine ⟨H₀.1,H₀.2.1,?_⟩
  intro b hb' Δ hΔ sen win base U₀
  refine smaller1064 (C:=fun m => (L.lab m).series) (T:=fun m z => T₀ (m,z))
    Δ I (fun m => letters996 P (L.b m)) levels (fun m z => Q (m,z)) (fun m z => Q' (m,z))
    ?_ win base E (H₀.2.2 b hb' Δ hΔ)
  filter_upwards [hq] with m hm
  exact .of_forall fun a => Body.comap_mono (hm a) _

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.corrected1073
