import SK1279End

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


open Finset WindowPrice Asymptotic ScaledModel Real LocalModel
attribute [local instance] Cone.costs OAI.NumberTheory.Beal.bose Test1162.fx Test1162.nx Page1181.fx Page1181.nx
set_option maxHeartbeats 11500000
set_option maxRecDepth 68000
variable {K F : Type} [Field K] [NumberField K] [Field F]
    {v : FinPlace K} {κ : ℝ} {n : ℕ} {A : Fin n → Test1162 K}
    {φ : InfinitePlace K → (K →+* ℂ)} (Q : Partition1162 A φ)
    {a : ℝ} (pp : ∀ i, Page1181 (A i) a)
    (P₀ : Finset Nat.Primes) (U : ∀ i, Win K (signal1256 Q i))
    (b : ℕ) (w : P₀ → F) (e : K →+* F)
open Gauss PowerPrice Erdos366.Noise
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped BigOperators


variable (S c off : ℝ)

def lift1280 (u : Fin Q.k) (z : orig1270 Q pp P₀ U b) (j : Fin (levels1276 Q u))
    (i : col1276 Q u) :=
  e (f1276 Q pp U (letters996 P₀ b) u z j i)

theorem bare1280 (t : edge1276 Q) (z : bundle1279 Q pp P₀ U b) :
    bare1142 (lift1280 Q pp P₀ U b e t.1) z.1 t.2.1 t.2.2 =
      e (bare1276 Q pp U (letters996 P₀ b) t z) := by
  rcases t with ⟨u,i,k⟩
  change Fin ((Q.c u).n + 1) at k
  refine Fin.lastCases ?_ (fun j => ?_) k
  · simp only [bare1276,bare1142,levels1276,Fin.lastCases_last,map_zero]
  · simp only [bare1276,bare1142,levels1276,Fin.lastCases_castSucc,lift1280]

theorem installed1280 (hle : ∀ s, (given1256 Q s).cut.I ≤ (U s).cut.I) :
    ∀ᶠ S : ℝ in atTop, ∀ (off β : ℝ), -a ≤ β →
    ∀ {T : ℕ → Type} [∀ j, Field (T j)] {D : Type} [Field D]
      (w' : ∀ j, P₀ → T j) (e' : ∀ j, K →+* T j) (σ : ∀ j, T j →+* D)
      (R : ∀ j, Rig (T j) (bundle1279 Q pp P₀ U j) (coords1262 Q)),
    (∀ j, (R j).coeff = array1279 Q pp P₀ U j (w' j) (e' j)) →
    (∀ j, (R j).env = env1276 Q pp U (letters996 P₀ j)) →
    let V := fun j => installedView1278 Q pp U (letters996 P₀ j) S off β
    let f := fun j => lift1280 Q pp P₀ U j (e' j)
    (∀ j, (V j).Separates) ∧
    (∀ j (L₀ : PriceModel) (q : Body L₀ (bundle1279 Q pp P₀ U j)),
        (Body.view L₀ (V j) + q).cost (R j).env =
          (Body.view L₀ (fullView1277 Q pp U (letters996 P₀ j) S off) + q).cost (R j).env) ∧
    ∀ j : ℕ, 0 < j →
      ((mapped332 (R j) (σ j)).Typed (fun i => (U i).cut.I) ∧ ∀ i, mode1178 Q i = true →
        ∀ k, (V j).Has (up (-S) - (up (S^2) - position1275 Q (a:=a) S 0 i))
          ((mapped332 (R j) (σ j)).coeff i k)) ∧ ∀ u i k,
      (mapped332 (R j) (σ j)).env.Typed (Q.c u).sector
        (bare1170 (D:=col1276 Q) (U:=orig1270 Q pp P₀ U) (levels1276 Q) P₀ σ f j u i k) ∧
      (mapped332 (R j) (σ j)).env.Typed (Q.c u).sector
        (noise1170 (levels1276 Q) P₀ (orig1270 Q pp P₀ U) (col1276 Q) j u i k) ∧
      (V j).Has (colder1277 Q S β ⟨u,i,k⟩)
        (bare1170 (D:=col1276 Q) (U:=orig1270 Q pp P₀ U) (levels1276 Q) P₀ σ f j u i k) ∧
      (V j).Has (noiseSite1277 Q S ⟨u,i,k⟩)
        (noise1170 (levels1276 Q) P₀ (orig1270 Q pp P₀ U) (col1276 Q) j u i k) := by
  filter_upwards [jointInstall1278 Q pp U] with S hs off β hb T _ D _ w' e' σ R hc he V f
  have : ∀ j, Nonempty (letters996 P₀ j) :=
    fun _ => ⟨fun _ => ⟨0,zero_lt_one.trans (Seed.one_lt_q ..)⟩⟩
  have h := fun j => hs (letters996 P₀ j) off β hb
  refine ⟨fun j => (h j).2.1,fun j L₀ q => ?_,fun j _ => ?_⟩
  · rw [he]
    exact (h j).2.2.2.2 L₀ q
  obtain ⟨_,_,ha,ht,_⟩ := h j
  refine ⟨ordinary1279 Q pp P₀ U j (w' j) (e' j) S (σ j) (R j) (hc j) (he j) hle (V j) ha,
    fun u i k => ?_⟩
  let t : edge1276 Q := ⟨u,i,k⟩
  have eq : bare1170 (D:=col1276 Q) (U:=orig1270 Q pp P₀ U) (levels1276 Q) P₀ σ f j u i k =
      (σ j).comp (e' j) ∘ bare1276 Q pp U (letters996 P₀ j) t :=
    funext fun z => congrArg (σ j) (bare1280 Q pp P₀ U j (e' j) t z)
  have ee : (mapped332 (R j) (σ j)).env = env1276 Q pp U (letters996 P₀ j) := he j
  rw [ee,eq]
  exact ⟨(typed1276 Q pp U (letters996 P₀ j) t).post _, sector1277 Q pp U (letters996 P₀ j) t,
    fun _ _ r => congrArg ((σ j).comp (e' j)) ((ht t).1 r), (ht t).2⟩


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.lift1280
#print axioms Erdos366.Skeleton.Neutral.bare1280
#print axioms Erdos366.Skeleton.Neutral.installed1280
