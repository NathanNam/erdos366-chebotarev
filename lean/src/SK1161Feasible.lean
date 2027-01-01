import SK1158Bill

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


open Gauss Finset Erdos366.Sim Erdos366.Noise
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Erdos366.Prices.Cut Erdos366.Prices.LocalCost Erdos366.Prices.Other
open scoped BigOperators
set_option maxHeartbeats 20000000
set_option maxRecDepth 100000
variable {K : Type} [Field K] [NumberField K]
local notation "Ω" => AlgebraicClosure K

/-- The admissible set for the original minimization is nonempty for every p and κ.
No analytic cost bound is used. -/
theorem feasible1161 (p : PairData181) (κ : ℝ) :
    ∃ c q u, sample1157 (K:=K) p κ c q u := by
  let D : Empty → Type := fun _ => Unit
  let N : Empty → ℕ := fun _ => 0
  let W : Unit → ∀ a, Plan692 (D a) (D a) (N a) := fun _ a => a.elim
  let x : Unit → ∀ a, Unit → ℕ → D a → ℂ := fun _ a => a.elim
  let m := (trial1150 W x one_pos).choose + 1
  let b := (trial1150 W x one_pos).choose_spec.choose + 1
  have im : NeZero m := ⟨Nat.succ_ne_zero _⟩
  let P : Finset Nat.Primes := {⟨2,Nat.prime_two⟩}
  have ip : Nonempty ↥P := ⟨⟨_,Finset.mem_singleton_self _⟩⟩
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω m
  let a₀ : P → Ω := fun t => Seed.root Ω t.val (index995 t.val b)
  let S : Set Ω := insert z (Set.range a₀)
  have hs : S.Finite := (Set.finite_range a₀).insert z
  have : Finite S := hs.to_subtype
  let L := IntermediateField.adjoin K S
  have hL : FiniteDimensional K L := IntermediateField.finiteDimensional_adjoin
    (fun u _ => Algebra.IsIntegral.isIntegral (R := K) u)
  let L' := L.restrictScalars ℚ
  have hL' : FiniteDimensional ℚ L' := FiniteDimensional.trans ℚ K L
  let F := IntermediateField.normalClosure ℚ L' Ω
  have fN : NumberField F := NumberField.of_module_finite ℚ F
  have fG : IsGalois ℚ F := by
    have : IsAlgClosure ℚ Ω := ⟨inferInstance,Algebra.IsAlgebraic.trans ℚ K Ω⟩
    exact IsGalois.normalClosure ℚ L' Ω
  have hle : L' ≤ F := L'.le_normalClosure
  have hinc {u : Ω} (hu : u ∈ S) : u ∈ F := hle (IntermediateField.subset_adjoin K S hu)
  let ι := (IntermediateField.inclusion hle).toRingHom.comp (algebraMap K L)
  let σ := F.val.toRingHom
  let ω : F := ⟨z,hinc (Set.mem_insert ..)⟩
  have ho : IsPrimitiveRoot ω m := IsPrimitiveRoot.of_map_of_injective (f:=σ) hz σ.injective
  let w : P → F := fun t => ⟨a₀ t,hinc (Set.mem_insert_of_mem _ (Set.mem_range_self t))⟩
  have hw (t : P) : IsPrimitiveRoot (w t) (gridSize b t.val - 1) :=
    IsPrimitiveRoot.of_map_of_injective (f:=σ) (primitive1135 P b Ω t) σ.injective
  let f : ∀ a, Unit → Fin (N a) → D a → F := fun a => a.elim
  have hi : ∀ a s j i, IsIntegral ℤ (f a s j i) := fun a => a.elim
  let X := Space1149 Unit D N P b
  let T : Trial F Empty X := {
    env := default
    tap := .copy 0 id
    S := Empty
    idx := fun _ => Unit
    site := fun s => s.elim
    coeff := fun s => s.elim
    sep := fun _ _ h => h 0 rfl
    unit := fun s => s.elim
    integral := fun s => s.elim }
  let sign : Unit → Empty → Bool := fun _ s => s.elim
  let radius : (K →+* ℂ) → Empty → ℝ := fun _ _ => 0
  have ha : T.Arch ι radius (fun _ => 0) sign := by
    intro φ y _
    refine ⟨fun _ _ => 0,fun _ _ _ => ?_,?_⟩
    · simp [T]
    · simp
  let r := samples1143 f (word1135 P b w)
  let hr := integral1145 P b w hw f hi
  let T₀ := joint1106 N T r 0 0 hr
  let g : InfinitePlace F → Unit := fun _ => ()
  let R : ∀ v a, Run692 K (W (g v) a) (v.embedding.comp ι) := fun _ a => a.elim
  let Z : InfinitePlace F → ∀ a, Matrix (D a) (D a) (MvPolynomial (D a) K) :=
    fun _ a => a.elim
  let Y := actual1120 N T r 0 0 hr ι b (W ∘ g) R Z
    (fun v a => mirror1125 v.embedding (r a))
  let sys := system196 p ι ((embedding196 K).comp σ)
  let y : Layout1106 D N Empty 0 → ℝ := 0
  let s := fun v : InfinitePlace F => change1076 (W (g v)) (radius (v.embedding.comp ι))
    (P:=Mark1106 D 0)
  let t := fun v => (deform197 T₀ (Y v)).mapCoeff
    (sys.arena.eval (state1075 y (s v) κ b 0))
  have ht (v) : (t v).Init sys.cold.lab.int := by
    obtain ⟨k,_⟩ := T₀.gears_unit
    apply Fam.init_coord (t:=t v) k
    intro u
    change sys.arena.eval (state1075 y (s v) κ b 0) (Y v u k) = 1
    have he (i : T.gears.idx) : T.gears.coeff u i = 1 := by
      simp [T]
    unfold Y actual1120 array1118
    rw [he,map_one,map_one,Fintype.prod_empty,mul_one,map_one]
  let B := fun v => Body.ofFam sys.cold.lab (t v) (ht v)
  have hB (v) : t v ∈ (B v).lower := (Body.ofFam_gen (ht v)).mem
  refine ⟨_,_,_,Empty,D,D,N,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    Unit,inferInstance,inferInstance,Unit,inferInstance,W,x,1,one_pos,m,im,b,Nat.le_succ _,
    Nat.le_succ _,Nat.succ_pos _,F,Empty,Unit,inferInstance,fN,fG,inferInstance,inferInstance,
    inferInstance,ι,0,0,g,ω,ho,P,ip,w,hw,f,hi,fun _ a => a.elim,0,le_rfl,fun _ a => a.elim,
    R,Z,fun a => a.elim,0,0,fun a => a.elim,fun _ a => a.elim,T,sign,radius,fun _ => 0,ha,
    σ,rfl,1,one_pos,y,B,hB,rfl,rfl,rfl⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.feasible1161
