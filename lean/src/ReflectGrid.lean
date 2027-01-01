import ReflectPartner
import ReflectSplit

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open NumberField GainLink.Packet GainLink Finset MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {M : ℕ}

namespace Reflection
variable (T : Slots K M) (D : Mesh) {x : Prof K} (y : Prof K)

def readSide (x : Prof K) (a : ℕ) : ℕ → ℝ := fun m => T.sample x a (D.z m)

def against (x : Prof K) (a : ℕ) (d : ℕ → ℝ) : ℝ :=
  mixed D (readSide T D x a) d -
    mirror D (readSide T D x (M-a)) d - mirror D d (readSide T D x (M-a))

def archMix (x y : Prof K) :=
  ∑ g, against T D x (T.label g) (gridValues D.z y g)

theorem embedding_sum (φ : K →+* ℂ) (q : Prof K) (hne : ∀ g : Aut K, partner φ g ≠ g) :
    archEmbedding D.N D.z q φ = ∑ g, labelGrid D.N D.z (gridValues D.z q g)
      (gridValues D.z q (partner φ g)) := by
  simp only [archEmbedding,ite_eq_right (hne _)]

omit [IsGalois ℚ K] in
theorem add_samples (x y : Prof K) (g : Aut K) :
    gridValues D.z (x+y) g = gridValues D.z x g + gridValues D.z y g := by
  funext m
  simp only [gridValues,Pi.add_apply,Nat.cast_add]

theorem embedding_mix (hx : LabelProfile T x) (φ : K →+* ℂ) :
    archEmbedding D.N D.z (x+y) φ - archEmbedding D.N D.z x φ -
      archEmbedding D.N D.z y φ = archMix T D x y := by
  have hd (g : Aut K) : partner φ g ≠ g :=
    fun h => T.distinct φ g (congrArg T.label h)
  have ha (g : Aut K) : readSide T D x (T.label g) = gridValues D.z x g :=
    funext fun m => T.sample_at hx g (D.z m)
  have hb (g : Aut K) : readSide T D x (M-T.label g) = gridValues D.z x (partner φ g) :=
    funext fun m => T.sample_neg hx φ g (D.z m)
  simp only [embedding_sum D φ _ hd,← sum_sub_distrib,add_samples,label_expand]
  simp only [sum_sub_distrib,archMix,against,ha,hb]
  rw [mirror_swap D φ (gridValues D.z x) (gridValues D.z y)]

theorem arch_mix (hx : LabelProfile T x) :
    D.A (x+y) - D.A x - D.A y = archMix T D x y := by
  simp only [Mesh.A,archGrid,← sub_div,← sum_sub_distrib,embedding_mix T D y hx]
  rw [sum_const, card_univ, Embeddings.card, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast (Module.finrank_pos (R:=ℚ) (M:=K)).ne')

end Reflection

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail
#print axioms Reflection.embedding_mix
#print axioms Reflection.arch_mix
