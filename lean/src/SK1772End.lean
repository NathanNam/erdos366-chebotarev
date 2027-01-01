import SK1772Cover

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


open Erdos366.FixedTaps WindowPrice
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open scoped NumberField BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
variable {X V : Type} [Finite X] [Nonempty X] {A : Env X} {I : Sector}
  {v : FinPlace E} {κ : ℝ} {f : X → V} (q : Table E A I f) (Z : ScaledModel v κ)
  (p : Finset Sector) (d₀ : Sector → ℝ)
omit [IsGalois ℚ E]

omit [Finite X] [Nonempty X] in
theorem encode1772 [Fintype V] [Nonempty V] (ht : A.Typed I f) :
    ∃ r : Table E A I f, r.modulus = Fintype.card V := by
  let m := Fintype.card V
  have hm : 0 < m := Fintype.card_pos
  let : NeZero m := ⟨hm.ne'⟩
  let := Fintype.ofFinite (ModO E m)
  have h : Fintype.card V ≤ Fintype.card (ModO E m) := by
    rw [← Nat.card_eq_fintype_card (α:=ModO E m),ModO.card]
    exact Nat.le_self_pow Module.finrank_pos.ne' m
  obtain ⟨e⟩ : Nonempty (V ↪ ModO E m) := Function.Embedding.nonempty_of_card_le h
  choose g hg using fun a : V => modO_surjective (e a)
  refine ⟨⟨g ∘ f,ht.post g,m,hm,?_⟩,rfl⟩
  intro x y
  simp only [Function.comp_apply,hg,EmbeddingLike.apply_eq_iff_eq]

theorem charge1772 (hp : I.Partition p) (hd : ∀ J, 0 < d₀ J) :
    ((patch1772 q p d₀).read Z).UB ⊥
      (Asymptotic.const Z.U ((∑ J ∈ p, d₀ J * J.mass) *
        ((Module.finrank ℚ E : ℝ) * Real.log q.modulus))) := by
  let e := fun J : Sector => d₀ J * J.mass * ((Module.finrank ℚ E:ℝ) * Real.log q.modulus)
  have eff : ∀ J ∈ p, ((tile1772 q d₀ J).read Z).UB ⊥ (Asymptotic.const Z.U (e J)) := by
    intro J hj
    rw [tile1772,dite_eq_left (hp.le hj), Test.read_tap,Tap.read]
    have aux := Read.tapMod_grow (c:=⟨I,J,hp.le hj⟩) (L:=Z.series) q.typed
      (hd J).le q.positive.ne'
    rw [Read.tapMod_nonpos q.typed le_rfl,sub_zero] at aux
    simpa only [e,mul_comm (d₀ J) J.mass] using aux
  rw [patch1772,Test.read_sum,Finset.sum_mul,map_sum]
  have bound := Read.ub_finset_sup (R:=fun J => (tile1772 q d₀ J).read Z)
    (S:=fun _ => ⊥) (e:=fun J => Asymptotic.const Z.U (e J)) eff
  exact bound.mono le_rfl (Finset.sup_le fun _ _ => le_rfl)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.encode1772
#print axioms Erdos366.Skeleton.Neutral.charge1772
