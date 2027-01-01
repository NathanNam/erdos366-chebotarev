import SK1075End
import SK1073End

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
open Erdos366.Noise
variable {H D K : Type} [Fintype D] [DecidableEq D] [Fintype H] [Field K] [NumberField K]
    {N : ℕ} (W : Plan692 H D N) (φ : K →+* ℂ) (freq : ℕ → D → ℝ)
set_option maxHeartbeats 2300000
set_option maxRecDepth 75000

def ambient1077 (run : Run692 K W φ) (κ M r₀ α S t : ℝ)
    (G₀ : Type) [Field G₀] [CharZero G₀] [Algebra.IsAlgebraic ℚ G₀] [IsAlgClosed G₀]
    (ι : K →+* G₀) (S₀ : Gauss.System ι) (Z : Gauss.Zoom S₀) (v : FinPlace K)
    {ν : Z.I → Type} [∀ j, Finite (ν j)]
    (m : ∀ j, Edge1074 D N → ν j) (w s : ∀ j, ν j → ℝ) : Prop :=
    let u := κ*M
    let l := fun k : Fin (W.bs.length+1) => freq k.val
    let R := max 0 u + 1
    let F := reserve977 α R r₀ (Fintype.card D)
    let B := width977 α R r₀ (Fintype.card D)
    let slots := fun j => edge1075 W (m j)
    let prices := fun j => state1075 (w j) (s j) κ (Z.b j) M
    let L := Z.coldLab v
    let σ : G₀ →+* L.B := S₀.arena.emb
    ∀ (I : Sector) (V : Type) [Finite V] [Nonempty V] (P : Finset Nat.Primes) (τ : G₀ →+* G₀),
    ∀ h : Fin W.bs.length → D → ℝ, (∀ k i, |h k i - clock967 t S k.castSucc| ≤ α) →
    let a := clock967 (N:=W.bs.length) t S
    let T := drop967 (N:=W.bs.length) t S (S^2)
    let levels := fun p : Fin (W.bs.length+1) × D => height961 h a p.1 p.2
    ∀ (T₀ : L.ι → Type) [∀ j, Finite (T₀ j)] [∀ j, Nonempty (T₀ j)]
      (Γ : ProbeCalculus.Internal.Ctx L.series T₀) (v₁ : ∀ j, T₀ j → V)
      (data : Fin W.bs.length → D → V → G₀),
    (∀ k i, Γ.Typed I (fun j z => data k i (v₁ j z))) →
    (∀ k i v', IsIntegral ℤ (data k i v')) →
    (∀ (k : Fin W.bs.length) i, Γ.At (fun _ => up (clock967 t S k.castSucc - α))
      (fun j z => data k i (v₁ j z))) →
    let X : L.ι → Type := fun _ => values1035 data
    let A := fun _ : L.ι => Env.atom I (values1035 data)
    let p := actual1035 data v₁
    let g := fun (k : Fin W.bs.length) (i : D) (v' : values1035 data) => v'.val (k,i)
    let proj := fun _ : L.ι => (id : values1035 data → values1035 data)
    let shift := max t ((W.bs.length:ℝ)*S + F) - t
    ∀ d : D → L.ι → ℕ,
    let z : L.I → H → L.B := fun j => draw1055 Z slots prices j ∘ some
    let m₀ : L.I → L.B := fun j => draw1055 Z slots prices j none
    let n₀ := fun i => letter998 (X:=X) P G₀ σ (Fin (W.bs.length+1) × D) (Fin.last W.bs.length,i) false
    let direct := fun (k : Fin W.bs.length) i => component1018 P σ proj (k.castSucc,i) (g k i) (RingHom.id G₀) false
    let other := fun (k : Fin W.bs.length) i => component1018 P σ proj (k.castSucc,i) (g k i) τ true
    let out := corrected1065 (ps:=run.ps) (σ.comp ι) z m₀ direct other n₀ W.e run.B run.r
    let q := fun j => ∑ i, (finite991 (L.series.lab j) (out i j) (d i j)).atSite (up (S^2))
    let Q := fun j => (q j).comap (fun z : T₀ j × (Fin (W.bs.length+1) × D → alphabet998 L P j) => (p j z.1,z.2))
    let r := fun i => baseline952 (S^2) (fun k => height961 h a k i) (fun k => T k*l k i)
    let E := I.mass * (Fintype.card D *
        ((2:ℝ) * ((W.bs.length+1:ℕ):ℝ) * (4*(4*B)^2/S))) -
      κ * debit1067 (bs:=W.bs) (e:=W.e) freq I W.ρ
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
      L.u (𝓝 0)

theorem project1077 (run : Run692 K W φ)
    (hstart : W.l = freq 0)
    (hlink : ∀ k : Fin W.bs.length, (W.bs.get k).l = freq (k.val+1))
    (hi : ∀ k : Fin W.bs.length, Function.Injective (freq (k.val+1)))
    (horder : ∀ i, StrictMono fun k : Fin (W.bs.length+1) => freq k.val i)
    (κ M r₀ α C : ℝ) (h₀ : 0 < r₀) (ha : 0 ≤ α) (hC : 0 ≤ C)
    (hl : ∀ (k : Fin (W.bs.length+1)) i, 2*r₀ ≤ freq k.val i)
    (hd : ∀ i, |κ * W.ρ i| ≤ α) :
    ∀ᶠ S : ℝ in atTop, ∀ t : ℝ, t ≤ C*S →
    ∀ (G₀ : Type) [Field G₀] [CharZero G₀] [Algebra.IsAlgebraic ℚ G₀] [IsAlgClosed G₀]
    (ι : K →+* G₀) (S₀ : Gauss.System ι) (Z : Gauss.Zoom S₀) (v : FinPlace K)
    (ν : Z.I → Type) [∀ j, Finite (ν j)]
    (m : ∀ j, Edge1074 D N → ν j) (w s : ∀ j, ν j → ℝ),
    (∀ j e, w j (m j e) = base1074 freq t S e / Z.b j) →
    (∀ j e, s j (m j e) = W.ρ ((align1074 W).symm e)) →
    ambient1077 W φ freq run κ M r₀ α S t G₀ ι S₀ Z v m w s := by
  let l := fun k : Fin (W.bs.length+1) => freq k.val
  let δ := fun (k : Fin (W.bs.length+1)) i => κ * track691 W.bs W.e W.ρ i k
  have hd' : ∀ k i, |δ k i| ≤ α := by
    intro k i
    cases k using Fin.cases with
    | zero => exact hd (W.e i)
    | succ k => simpa only [δ,track691,Fin.cases_succ] using hd ((W.bs.get k).e i)
  have hB : Erdos366.Head.ordered (l 0) run.B := by rw [show l 0 = W.l from hstart.symm]; exact run.ho
  filter_upwards [corrected1073 W.labels l (κ*M) r₀ α C hlink hi h₀ ha hC horder hl]
    with S hp t ht G₀ iG iCh iAl iCl ι S₀ Z v ν iν m w s hw hs
  have hm := onCold1075 W Z freq t S κ M m w s hw hs
  unfold ambient1077
  intro u l' R F B slots prices L σ I V iV nV P τ
  rw [← correction1067 (bs:=W.bs) (e:=W.e) freq I W.ρ κ]
  intro h hh a T levels T₀ tF tX Γ v₁ data hg hint hat X A p g proj shift d
  exact hp K G₀ ι S₀ Z v W.ρ (tail W.p) φ run.d run.ps run.hp run.B run.r hB run.hr
    I V P τ t ht δ hd' h hh T₀ Γ v₁ data hg hint hat d (fun j => Option (ν j)) slots prices hm

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.ambient1077
#print axioms Erdos366.Skeleton.Neutral.project1077
