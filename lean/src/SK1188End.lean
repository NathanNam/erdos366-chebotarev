import SK1162Actual
import SK1187End
import SK1072End
import SK1075End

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
open Real Finset Sensor Profile Erdos366.Chain
variable {I D : Type} [Fintype D] [DecidableEq D]
    {bs : List (Link I D)} {e : D → I}
    (hb : Function.Bijective (Erdos366.Affine.label bs e))
set_option maxHeartbeats 1100000
set_option maxRecDepth 33000

open Matrix MvPolynomial Gauss OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
variable {K F : Type} [Field K] [NumberField K] [Field F] [CharZero F]
    [Algebra.IsAlgebraic ℚ F] {ι : K →+* F} {S : Gauss.System ι}
    (Z : Gauss.Zoom S) (p : FinPlace K)
local notation "f₀" => S.arena.emb.comp ι
variable [Fintype I] {ρ : I → ℝ} {T : Matrix D D ℂ} {φ : K →+* ℂ} {a : ℝ}
    {ps : Program I D K}


variable [IsAlgClosed F]

theorem recast1188 {n : ℕ} (hn : bs.length = n) (u : ℝ) {G : ℝ} (hg : 2*(max 0 u+1) < G)
    (l w : Fin (n+1) → D → ℝ)
    (hl : ∀ j : Fin bs.length, (bs.get j).l = l (Fin.cast hn j).succ)
    (hw : ∀ k i, G ≤ w k i)
    (ho : ∀ k i j, l k i < l k j → w k i + G ≤ w k j)
    {ν : Z.I → Type} [∀ j, Finite (ν j)]
    (slots : ∀ j, Option I → ν j) (prices : ∀ j, ν j → ℝ)
    (match₀ : ∀ j i, prices j (slots j i) = weight1056 hb Z (fun k => w (Fin.cast (congrArg Nat.succ hn) k)) u j i)
    (hp : Prepared ρ T φ a bs ps) :
    let L := Z.coldLab p
    let z := fun j => draw1055 Z slots prices j ∘ some
    let t := fun j => draw1055 Z slots prices j none
    (∀ k i, ∀ᶠ j in L.u, ∀ s,
      (L.lab j).av (feeds1053 f₀ (z j) (t j) ((length1054 hp).trans hn) k i s) ≤ exp (-(G/2/L.b j))) ∧
    (∀ k, ∀ᶠ j in L.u, ∀ i r,
      (L.lab j).av (mix1053 f₀ (z j) (t j) ((length1054 hp).trans hn) k i r) ≤
        exp (-(safe936 (w k.succ) (max 0 u+1) i r/L.b j))) ∧
    (∀ i, ∀ᶠ j in L.u, (L.lab j).av (z j (e i)) = exp (-(w 0 i /L.b j))) := by
  subst n
  exact chain1071 hb Z p u hg l w hl hw ho slots prices match₀ hp

omit [Fintype I] in
theorem coeffCast1188 {n : ℕ} (hn : bs.length = n) (κ t S : ℝ)
    (ρ₁ : I → ℝ) (freq : ℕ → D → ℝ) (l : Fin (n+1) → D → ℝ)
    (ho : ∀ k, freq (Fin.val k) = l k) :
    coeff962 (fun k : Fin (bs.length+1) => freq k.val)
        (fun k i => κ * track691 bs e ρ₁ i k) (drop967 t S (S^2)) =
    fun k => coeff962 l (fun j i => κ * track691 bs e ρ₁ i
        (Fin.cast (congrArg Nat.succ hn.symm) j)) (drop967 t S (S^2))
        (Fin.cast (congrArg Nat.succ hn) k) := by
  subst n
  rw [show (fun k : Fin (bs.length+1) => freq k.val) = l from funext ho]
  rfl
end

open Finset Real Sensor Profile Asymptotic ScaledModel ProbeCalculus.World
open Erdos366.Chain Gauss Erdos366.Noise
attribute [local instance] Cone.costs Test1162.fx Test1162.nx
attribute [local instance] OAI.NumberTheory.Beal.bose
set_option maxHeartbeats 34000000
set_option maxRecDepth 100000
variable {K : Type} [Field K] [NumberField K] {b : ℕ} {T' : Fin b → Test1162 K}
    (A₀ : Cascade1162 T') {H : Type} [Fintype H] (W : Plan692 H (Fin A₀.m) A₀.n)
    {φ : K →+* ℂ} (run : Run692 K W φ) (κ M : ℝ)

omit [Fintype H] in
theorem debit1188 :
    (∑ k : Fin (A₀.n+1), ∑ i, A₀.sector.mass *
      (κ * track691 W.bs W.e W.ρ i (Fin.cast (congrArg Nat.succ W.len.symm) k)) / A₀.edge k i) =
    κ * (∑ i, ∑ j : Fin (W.bs.length+1), masses1186 A₀ j.val i *
      track691 W.bs W.e W.ρ i j) := by
  rw [Finset.sum_comm,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (finCongr (congrArg Nat.succ W.len.symm)) _ _ fun k => ?_
  change _ = κ * (masses1186 A₀ k.val i * track691 W.bs W.e W.ρ i
    (Fin.cast (congrArg Nat.succ W.len.symm) k))
  rw [masses1186,on1186]
  ring

theorem replace1188 (hlink : ∀ k : Fin W.bs.length, (W.bs.get k).l = freq1186 A₀ (k.val+1)) :
    ∃ F B : ℝ, 0 ≤ F ∧ 0 ≤ B ∧ ∀ᶠ S : ℝ in atTop,
    ∀ (G₀ : Type) [Field G₀] [CharZero G₀] [Algebra.IsAlgebraic ℚ G₀] [IsAlgClosed G₀]
      (η : K →+* G₀) (S₀ : Gauss.System η) (Z : Gauss.Zoom S₀) (v : FinPlace K),
    let L := Z.coldLab v
    let σ : G₀ →+* L.B := S₀.arena.emb
    ∀ (P : Finset Nat.Primes) (τ : G₀ →+* G₀)
      (T₀ : L.ι → Type) [∀ j, Finite (T₀ j)] [∀ j, Nonempty (T₀ j)]
      (Δ : ∀ m, ProbeCalculus.Internal.Ctx (L.lab m).series (fun z => T₀ (m,z)))
      (v₁ : ∀ j, T₀ j → ∀ u, (T' u).X), extends1162 L S Δ T' v₁ →
    ∀ (ν : Z.I → Type) [∀ j, Finite (ν j)]
      (m : ∀ j, Edge1074 (Fin A₀.m) A₀.n → ν j) (y s : ∀ j, ν j → ℝ),
    (∀ j e, y j (m j e) = base1074 (freq1186 A₀) (start1162 A₀ S) S e / Z.b j) →
    (∀ j e, s j (m j e) = W.ρ ((align1074 W).symm e)) →
    let N := A₀.n
    let D := Fin A₀.m
    let I := A₀.sector
    let l := A₀.edge
    let h := levels1162 A₀ S
    let t := start1162 A₀ S
    let a := clock967 (N:=N) t S
    let T := drop967 (N:=N) t S (S^2)
    let levels := fun p : Fin (N+1) × D => height961 h a p.1 p.2
    let data := signal1162 A₀ η
    let X : L.ι → Type := fun _ => values1035 data
    let A := fun _ : L.ι => Env.atom I (values1035 data)
    let p := actual1035 data v₁
    let g := fun (k : Fin N) (i : D) (v' : values1035 data) => v'.val (k,i)
    let proj := fun _ : L.ι => (id : values1035 data → values1035 data)
    let shift := max t ((N:ℝ)*S + F) - t
    ∀ d : D → L.ι → ℕ,
    let slots := fun j => edge1075 W (m j)
    let prices := fun j => state1075 (y j) (s j) κ (Z.b j) M
    let z : L.I → H → L.B := fun j => draw1055 Z slots prices j ∘ some
    let gate : L.I → L.B := fun j => draw1055 Z slots prices j none
    let n₀ := fun i => letter998 (X:=X) P G₀ σ (Fin (N+1) × D) (Fin.last N,i) false
    let direct := fun (k : Fin N) i => component1018 P σ proj (k.castSucc,i) (g k i) (RingHom.id G₀) false
    let other := fun (k : Fin N) i => component1018 P σ proj (k.castSucc,i) (g k i) τ true
    let out := result1058 (ps:=run.ps) (σ.comp η) z gate direct other n₀
    let q := fun j => ∑ i, (finite991 (L.series.lab j) (fun s => z j.1 (W.e i) * out i j s) (d i j)).atSite (up (S^2))
    let Q := fun j => (q j).comap (fun z : T₀ j × (Fin (N+1) × D → alphabet998 L P j) => (p j z.1,z.2))
    let r := fun i => baseline952 (S^2) (fun k => height961 h a k i) (fun k => T k*l k i)
    let sen := fun m => sensor1037 I (fun z => alphabet998 L P (m,z)) levels (Δ m) (fun z => Q (m,z))
    let win := fun m => window1037 ((Δ m).shift (fun _ => up shift))
      (layers1042 I A σ proj l (fun k i => h k i + shift) g m) (fun z => p (m,z))
    let base := baseline1038 L I P levels r
    let U₀ := LocalModel.U L.B
    (∀ᶠ m in L.u, Tendsto (sen m) U₀ (𝓝 (real1046 U₀ (sen m))) ∧
      Tendsto (win m) U₀ (𝓝 (real1046 U₀ (win m)))) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ m in L.u,
      real1046 U₀ (sen m) - base m - real1046 U₀ (win m) ≤
        -(κ * (∑ i, ∑ j : Fin (W.bs.length+1), masses1186 A₀ j.val i *
          track691 W.bs W.e W.ρ i j)) + I.mass * B/S + ε := by
  let δ := fun (k : Fin (A₀.n+1)) i =>
      κ * track691 W.bs W.e W.ρ i (Fin.cast (congrArg Nat.succ W.len.symm) k)
  let R := max 0 (κ*M) + 1
  let C := |((T' (A₀.page ⟨0,A₀.hn⟩)).level : ℝ)|
  have hpos (k : Fin (A₀.n+1)) (i : Fin A₀.m) : 0 < A₀.edge k i := by
    simpa only [on1186] using positive1186 A₀ k i
  obtain ⟨α,hα⟩ := (show ∀ᶠ α : ℝ in atTop, ∀ k i, |δ k i| ≤ α from
    eventually_all.mpr fun k =>
      eventually_all.mpr fun i => eventually_ge_atTop _).exists
  obtain ⟨γ,hspread,hγ⟩ := ((spread1051 A₀.edge C α hpos).and
    (self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ)))).exists
  have hg : 0 < γ := hγ
  obtain ⟨F,B,hF,hB,h56⟩ := proveSource56 A₀ δ R (γ/2)
    (by unfold R; positivity) (half_pos hg)
  refine ⟨F,B,hF,hB,?_⟩
  filter_upwards [h56,hspread,eventually_gt_atTop (2*R/γ),
    eventually_ge_atTop (0:ℝ)] with S hs hsep hS hS₀
  intro G₀ iG iCh iAl iCl η S₀ Z v L σ P τ T₀ tF tX Δ v₁ hΔ ν iν m y s hy hs₀
    N D I l h t a T levels data X A p g proj shift d slots prices z gate
  let w := coeff962 A₀.edge δ (drop967 t S (S^2))
  have hgap : 2*R < γ*S := by
    rw [mul_comm γ]
    exact (div_lt_iff₀ hg).mp hS
  have ht : t ≤ C*S := mul_le_mul_of_nonneg_right (neg_le_abs _) hS₀
  obtain ⟨hw,ho⟩ := hsep t ht δ hα
  have hl (k : Fin W.bs.length) :
      (W.bs.get k).l = A₀.edge (Fin.cast W.len k).succ := by
    rw [hlink]
    exact on1186 A₀ (Fin.cast W.len k).succ
  have hm := onCold1075 W Z (freq1186 A₀) t S κ M m y s hy hs₀
  dsimp only at hm
  rw [coeffCast1188 (e:=W.e) W.len κ t S W.ρ (freq1186 A₀) A₀.edge (on1186 A₀)] at hm
  obtain ⟨hfeed,hmix,hhead⟩ := recast1188 W.labels Z v W.len
    (κ*M) hgap A₀.edge w hl hw ho slots prices hm run.hp
  rw [show γ*S/2 = γ/2*S by ring] at hfeed
  let len := (length1054 run.hp).trans W.len
  let f := σ.comp η
  have result := hs v 0 L P G₀ η σ T₀ Δ v₁ hΔ
    (Fin A₀.m ⊕ Fin A₀.m) (fun _ _ => target1059)
    (fun _ _ => action1059 τ) (fun _ _ => invert1059)
    (fun k i a j => feeds1053 f (z j) (gate j) len k i a)
    (fun k j => mix1053 f (z j) (gate j) len k)
    (fun i j => z j (W.e i)) hfeed hmix hhead
  have hout := actual1059 (L:=L) (X:=X) f z gate len P σ proj g τ
  dsimp only at hout
  dsimp only
  rw [← hout,← debit1188 A₀ W κ]
  exact result d

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.recast1188
#print axioms Erdos366.Skeleton.Neutral.coeffCast1188
#print axioms Erdos366.Skeleton.Neutral.debit1188
#print axioms Erdos366.Skeleton.Neutral.replace1188
