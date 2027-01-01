import SK1270End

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


theorem alphabet1271 (p : P₀) :
    b^2 ≤ Nat.card (letters996 P₀ b) := by
  let e : Fin (size995 p.val b) → letters996 P₀ b := fun z =>
    Function.update (fun q : P₀ => (⟨0,zero_lt_one.trans (Seed.one_lt_q ..)⟩ :
      Fin (Seed.q q.val (index995 q.val b)))) p z
  have he : Function.Injective e := by
    intro x y h
    simpa [e,Function.update] using! congrFun h p
  have ht : b^2 ≤ size995 p.val b := by exact_mod_cast (bounds995 p.val b).1
  exact ht.trans ((Nat.card_fin _).symm.le.trans (Nat.card_le_card_of_injective e he))

theorem size1271 (p : P₀) (i : Ordinary1178 Q) :
    b^2 ≤ Nat.card (orig1270 Q pp P₀ U b) := by
  let L₀ := letters996 P₀ b
  have : Nonempty L₀ := ⟨fun _ => ⟨0,zero_lt_one.trans (Seed.one_lt_q ..)⟩⟩
  let e := order1269 Q pp U L₀ i
  let z := Classical.arbitrary (orig1270 Q pp P₀ U b)
  let k := fun l : L₀ => e.symm ((e z).1,l)
  refine (alphabet1271 P₀ b p).trans (Nat.card_le_card_of_injective k ?_)
  intro l t h
  exact (Prod.mk.inj (e.symm.injective h)).2

abbrev signChoices1271 : Fintype (Var (orig1270 Q pp P₀ U b) (coords1262 Q) → Bool) :=
  Fintype.ofFinite _
attribute [local instance] signChoices1271

variable [Nonempty P₀]
theorem arch1271 (hφ : ∀ v, InfinitePlace.mk (φ v) = v)
    (hx : ∀ i z, ((U i).x z:K) / ((U i).d:K) = arg1162 (A i.1.1) i.1.2 z)
    (hw : ∀ p : P₀, IsPrimitiveRoot (w p) (gridSize b p.val - 1))
    (hb : 2 ≤ b) (hsize : b^2 ≤ Nat.card (orig1270 Q pp P₀ U b))
    (env : Env (orig1270 Q pp P₀ U b)) (view : View Plane (orig1270 Q pp P₀ U b))
    (sep : view.Separates) (site : Ordinary1178 Q → Plane) (C₀ : ℝ) :
    ∃ R : Rig F (orig1270 Q pp P₀ U b) (coords1262 Q), R.env = env ∧
      R.coeff = matrix1270 Q pp P₀ U b w e ∧
      (raw1172 R b (by omega) hsize view sep site).Arch e
        (fun σ => mixedRadius1176 (fun s => mode1178 Q s = true)
          (radii1177 (arg1178 Q (old1270 Q pp P₀ U b)) (temp1178 Q) (mode1178 Q)
            (denominators1263 Q U) (bound1178 Q) σ)
          (mass1178 Q) (C₀+1/2) b)
        (fun _ => ∑ s, @ite ℝ (mode1178 Q s = true) (Classical.propDecidable _)
          (b * (mass1178 Q s / 2 * (1+1/(b:ℝ)^2))) 0) id := by
  have hd (s) : denominators1263 Q U s ≠ 0 := by
    unfold denominators1263
    exact_mod_cast (U s).ne
  have hi (s) : IsIntegral ℤ (denominators1263 Q U s) := (U s).d.property
  have hm (s : Ordinary1178 Q) (z : (A s.1.1).X) :
      IsIntegral ℤ (denominators1263 Q U s * arg1162 (A s.1.1) s.1.2 z) := by
    have hne : ((U s).d : K) ≠ 0 := hd s
    rw [← hx,denominators1263,mul_div_cancel₀ _ hne]
    exact ((U s).x z).property
  let L₀ := letters996 P₀ b
  have : Nonempty L₀ := ⟨fun _ => ⟨0,zero_lt_one.trans (Seed.one_lt_q ..)⟩⟩
  have : Nonempty (old1270 Q pp P₀ U b) := nonempty1269 Q pp U L₀
  exact partition1178 Q P₀ b w hw (order1269 Q pp U L₀) e
    (final1268 Q pp U L₀) (count1268 Q U) (part1268 Q pp U L₀)
    hφ (denominators1263 Q U) hd hi hm hb hsize env view sep site
    (fun i _ => atMost1268 Q U i) C₀

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.alphabet1271
#print axioms Erdos366.Skeleton.Neutral.size1271
#print axioms Erdos366.Skeleton.Neutral.signChoices1271
#print axioms Erdos366.Skeleton.Neutral.arch1271
