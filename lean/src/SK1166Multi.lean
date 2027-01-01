import SK1163Restore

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


open Finset Real LocalModel LocalModel.BoseImpl Seed ProbeCalculus Profile
attribute [local instance] Cone.costs OAI.NumberTheory.Beal.bose
set_option maxHeartbeats 24000000
set_option maxRecDepth 78000
variable {A : Type} [Field A] [CharZero A] [IsAlgClosed A]
    (I : Sector) (P₀ : Finset Nat.Primes)
open Asymptotic ScaledModel Sensor World
open ProbeCalculus.Internal.Ctx WindowPrice.Mux.Schedule.Run
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    (M : ScaledModel v κ) (ι₀ : A →+* M.B)
    {N : ℕ} {J : Type} [Fintype J]
    (c : J → Sensor.Curve N) (u : J → Fin (N+1) → ∀ k, M.R k)

abbrev flat1166 (N : ℕ) (J : Type) (k : M.ι) :=
  Fin (N+1) × J → alphabet998 M P₀ k

abbrev freshEnv1166 (N : ℕ) (J : Type) [Fintype J] (k : M.ι) :=
  Env.pi (fun _ : Fin (N+1) × J => Env.atom I (alphabet998 M P₀ k))

def split1166 (N : ℕ) (J : Type) (k : M.ι) :
    flat1166 P₀ M N J k ≃ (J → vec1163 P₀ M N k) where
  toFun w i j := w (j,i)
  invFun y z := y z.2 z.1
  left_inv _ := rfl
  right_inv _ := rfl

theorem splitIso1166 (N : ℕ) (J : Type) [Fintype J] :
    ∀ᶠ k in M.U, (freshEnv1166 I P₀ M N J k).IsIso
      (Env.pi (fun _ : J => env1163 I P₀ M N k)) (split1166 P₀ M N J k) :=
  .of_forall fun _ _ _ _ => ⟨fun h i j => h (j,i),fun h z => h z.2 z.1⟩

def flatten1166 (R : J → Read M.series (env1163 I P₀ M N)) :
    Read M.series (freshEnv1166 I P₀ M N J) :=
  (Read.pi R).comap (fun k => split1166 P₀ M N J k)

theorem flatCost1166 (R : J → Read M.series (env1163 I P₀ M N)) :
    (flatten1166 I P₀ M R).cost = ∑ i, (R i).cost :=
  (Read.cost_comap (splitIso1166 I P₀ M N J) (Read.pi R)).trans (Read.pi_cost R)

theorem flatSees1166 (R : J → Read M.series (env1163 I P₀ M N))
    {W : World M.series} {z : W.Val (flat1166 P₀ M N J)} :
    W.Sees (flatten1166 I P₀ M R) z ↔
      W.Assigns (freshEnv1166 I P₀ M N J) z ∧
      ∀ i, W.Sees (R i) (fun k w j => z k w (j,i)) := by
  have hl : ∀ᶠ k in M.U, (freshEnv1166 I P₀ M N J k).Local
      (Env.pi (fun _ : J => env1163 I P₀ M N k)) (split1166 P₀ M N J k) :=
    .of_forall fun _ _ _ _ h i j => h (j,i)
  rw [flatten1166,sees_comap hl,sees_pi]
  rfl

theorem flatBase1166 (hc : ∀ i, (c i).Valid) :
    flatten1166 I P₀ M (fun i => base1163 I P₀ M (c i)) =
      noise986 M.series I (alphabet998 M P₀)
        (fun z : Fin (N+1) × J => (c z.2).level z.1) := by
  refine Read.ext fun W z ha => ?_
  rw [flatSees1166, and_iff_right ha, noise986, sees_pi]
  constructor
  · rintro h ⟨j,i⟩
    have h₀ := sees_pi.mp (h i) j
    rw [Read.raise_bot ((hc i).level j)] at h₀
    exact h₀
  · intro h i
    apply sees_pi.mpr
    intro j
    rw [Read.raise_bot ((hc i).level j)]
    exact h (j,i)

theorem flatNoise1166 (hp : v.resPrime ∈ P₀) (hc : ∀ i, (c i).Valid)
    (ht : ∀ i j, (c i).level j < (c i).H)
    (hu : ∀ i j, M.Val (u i j) ((c i).slope j)) :
    (noise986 M.series I (alphabet998 M P₀)
        (fun z : Fin (N+1) × J => (c z.2).level z.1)).cost +
        ∑ i, toll M I (c i).resid ≤
      (flatten1166 I P₀ M (fun i => alone1163 I P₀ M ι₀ (c i) (u i))).cost := by
  rw [← flatBase1166 I P₀ M c hc, flatCost1166, flatCost1166, ← sum_add_distrib]
  exact sum_le_sum fun i _ => actualNoise1163 I P₀ M ι₀ (c i) (u i) hp (hc i) (ht i) (hu i)

variable {X D : M.ι → Type} [∀ k, Finite (X k)] [∀ k, Nonempty (X k)]
    [∀ k, Finite (D k)] [∀ k, Nonempty (D k)]
    {A₀ : ∀ k, Env (X k)} {Γ : ProbeCalculus.Internal.Ctx M.series D}
    {p₀ : ∀ k, D k → X k}

/-- Spectral 3777–89. Decouple all columns at once. The signals may
be dependent in the ambient context. The new symbols have the actual
flat edge/column indexing, with a different height at each position. -/
theorem multi1166 (hp : v.resPrime ∈ P₀) (hc : ∀ i, (c i).Valid)
    (ht : ∀ i j, (c i).level j < (c i).H)
    (hu : ∀ i j, M.Val (u i j) ((c i).slope j))
    (x : J → ∀ k, X k → M.R k) (hx : ∀ i, ∀ᶠ k in M.U, (A₀ k).Typed I (x i k))
    (ha : Γ.Assigns A₀ p₀) :
    let B := freshEnv1166 I P₀ M N J
    let m := fun i k (z : X k × flat1166 P₀ M N J k) =>
      x i k z.1 + mix1163 P₀ M ι₀ (u i) k (fun j => z.2 (j,i))
    let b := noise986 M.series I (alphabet998 M P₀)
      (fun z : Fin (N+1) × J => (c z.2).level z.1)
    let f := fun i => M.win I .id 0 (c i).cap
    let g := fun i => M.win I .id 0 (c i).full
    let R := b.right A₀ ⊔ univ.sup (fun i => (g i).read (m i))
    Γ.eval (univ.sup (fun i => (f i).read (x i)) : Read M.series A₀) p₀ +
        b.cost + (∑ i, toll M I (c i).resid) ≤
      (Γ.prod (base M.series B)).eval R (ProbeCalculus.Internal.grid p₀ (fun _ => id)) := by
  intro B m b f g R
  let Z := fun k => (A₀ k).prod (B k)
  let S : Read M.series A₀ := univ.sup (fun i => (f i).read (x i))
  let U : Read M.series A₀ := univ.sup (fun i => (g i).read (x i))
  let T := flatten1166 I P₀ M (fun i => alone1163 I P₀ M ι₀ (c i) (u i))
  have hy := fun i => typeMix1163 I P₀ M ι₀ (u i)
  have hm (i : J) : ∀ᶠ k in M.U, (Z k).Typed I (m i k) := by
    filter_upwards [hx i,hy i] with k h₁ h₂
    intro x y e
    exact congrArg₂ (· + ·) (h₁ e.1)
      (h₂ (x:=fun j => x.2 (j,i)) (x':=fun j => y.2 (j,i)) (fun j => e.2 (j,i)))
  have hb := assigns_base M.series B
  have hfg (i : J) : f i ≤ g i := M.win_mono (hc i).radial_cap
    (hc i).radial_full (fun r _ => (c i).cap_le_full r)
  have hbase {W : World M.series} {z : W.Val (flat1166 P₀ M N J)}
      (h : W.Sees b z) (i : J) :
      W.Sees (base1163 I P₀ M (c i)) (fun k w j => z k w (j,i)) := by
    change W.Sees (noise986 M.series I (alphabet998 M P₀)
      (fun z : Fin (N+1) × J => (c z.2).level z.1)) z at h
    rw [← flatBase1166 I P₀ M c hc] at h
    exact ((flatSees1166 I P₀ M _).mp h).2 i
  have hf : S.left B ≤ R := by
    refine Read.le_iff.mpr fun W z h => sees_left.mpr ⟨h.assigns,?_⟩
    obtain ⟨h₁,h₂⟩ := sees_sup.mp h
    have hz := (sees_right.mp h₁).2
    have hA := (assigns_prod.mp h.assigns).1
    refine sees_finset_sup.mpr ⟨hA,fun i hi => (sees_read (hx i)).mpr ⟨hA,?_⟩⟩
    have hm' := (sees_read (hm i)).mp ((sees_finset_sup.mp h₂).2 i hi)
    exact (has_add_right (capNoise1163 I P₀ M ι₀ (c i) (u i) (hc i) (hu i)
      (hbase hz i))).mp (hm'.2.mono (hfg i))
  have hrec : T.right A₀ ≤ R ⊔ U.left B := by
    refine Read.le_iff.mpr fun W z h => sees_right.mpr ⟨h.assigns,?_⟩
    obtain ⟨h₁,h₂⟩ := sees_sup.mp h
    obtain ⟨h₃,h₄⟩ := sees_sup.mp h₁
    have hz := (sees_right.mp h₃).2
    refine (flatSees1166 I P₀ M _).mpr ⟨hz.assigns,fun i => ?_⟩
    have h₀ := hbase hz i
    refine sees_sup.mpr ⟨h₀,(sees_read (hy i)).mpr ⟨h₀.assigns,?_⟩⟩
    have xu := (sees_finset_sup.mp (sees_left.mp h₂).2).2 i (mem_univ i)
    have xm := (sees_finset_sup.mp h₄).2 i (mem_univ i)
    exact (has_add_left ((sees_read (hx i)).mp xu).2).mp ((sees_read (hm i)).mp xm).2
  rw [add_assoc]
  refine le_trans (add_le_add le_rfl (flatNoise1166 I P₀ M ι₀ c u hp hc ht hu)) ?_
  exact eval_decouple' ha hb hf U hrec


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.flat1166
#print axioms Erdos366.Skeleton.Neutral.freshEnv1166
#print axioms Erdos366.Skeleton.Neutral.split1166
#print axioms Erdos366.Skeleton.Neutral.splitIso1166
#print axioms Erdos366.Skeleton.Neutral.flatten1166
#print axioms Erdos366.Skeleton.Neutral.flatCost1166
#print axioms Erdos366.Skeleton.Neutral.flatSees1166
#print axioms Erdos366.Skeleton.Neutral.flatBase1166
#print axioms Erdos366.Skeleton.Neutral.flatNoise1166
#print axioms Erdos366.Skeleton.Neutral.multi1166
