import CarryQuad

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open GainLink.Packet GainLink NumberField Finset Filter MeasureTheory
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4600000
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {G : Type} {H : Mesh}

theorem Quad.right {f : Profile G → ℝ} (hf : Quad H f) (d : ℝ) :
    Quad H (fun a => f a * d) := by
  simpa only [mul_comm d] using Quad.scale d hf

theorem Quad.negative {f : Profile G → ℝ} (hf : Quad H f) : Quad H (fun a => -f a) := by
  simpa only [neg_one_mul] using Quad.scale (-1) hf

theorem evalPair (H : Mesh) (g h : G) (t u : ℝ) :
    Quad H (fun a : Profile G => (a g t : ℝ) * (a h u : ℝ)) := by
  apply Quad.prod <;> intros <;> simp

theorem contact_quad (H : Mesh) : Quad H (H.C (K:=K)) := by
  unfold Mesh.C fullContact
  refine Quad.series (fun a ha => full_summable ha H.positive _) (fun p => ?_)
  unfold fullContactPrime
  refine Quad.sum _ (fun v _ => Quad.scale _ ?_)
  unfold fullContactAt
  apply Quad.scale
  refine Quad.int (fun a ha => full_integrable ha H.positive _ v) (fun u => ?_)
  unfold fullFn fullTotal
  refine Quad.div (Quad.div (Quad.sum _ (fun i _ => Quad.sum _ (fun j _ =>
    Quad.scale _ (Quad.sum _ (fun g _ => Quad.sum _ (fun h _ => ?_)))))) _) _
  simp only [mul_assoc]
  exact Quad.scale _ (evalPair H _ _ _ _)

theorem arch_quad (H : Mesh) : Quad H (H.A (K:=K)) := by
  unfold Mesh.A archGrid archEmbedding labelGrid
  refine Quad.div (Quad.sum _ (fun φ _ => Quad.sum _ (fun g _ => ?_))) _
  refine Quad.sub (Quad.add (Quad.sum _ (fun i _ => ?_))
    (Quad.sum _ (fun i _ => Quad.sum _ (fun j _ => ?_))))
    (Quad.sum _ (fun i _ => Quad.sum _ (fun j _ => ?_)))
  · simp only [gridDiag,diagonalSource,gridValues,pow_two]
    exact (((evalPair H _ _ _ _).div _).right _).right _
  · simp only [gridCross,crossSource,gridValues]
    exact ((evalPair H _ _ _ _).negative.div _).right _
  · simp only [gridReflect,reflectionSource]
    apply Quad.right
    apply Quad.div
    apply Quad.prod
    · intros; simp [gridValues]
    · intros; split <;> simp [gridValues]

theorem B_plus [Fintype G] (a b : Profile G) (ha : H.Step a) (hb : H.Step b) :
    B (a+b) = B a + B b := by
  unfold B
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro g _
  simp only [Pi.add_apply,Nat.cast_add,add_div]
  exact integral_add (Mesh.intB ha _) (Mesh.intB hb _)

theorem R_plus [Fintype G] (a b : Profile G) (ha : H.Step a) (hb : H.Step b) :
    R (a+b) = R a + R b := by
  unfold R
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro g _
  simp only [Pi.add_apply,Nat.cast_add,add_div]
  exact integral_add (Mesh.intR ha _) (Mesh.intR hb _)

theorem R2_quad [Fintype G] (H : Mesh) : Quad H (R2 (G:=G)) := by
  unfold R2
  refine Quad.sum _ (fun g _ => Quad.int (fun a ha => Mesh.finite ha g) (fun u => ?_))
  simp only [pow_two]
  exact (evalPair H _ _ _ _).div _

theorem energy_quad (H : Mesh) : Quad H (H.value (K:=K)) := by
  unfold Mesh.value
  exact (((arch_quad H).add (Quad.scale _ (R2_quad H))).add
    ((Quad.prod B_plus R_plus).div _)).sub (contact_quad H)

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail
#print axioms contact_quad
#print axioms arch_quad
#print axioms energy_quad
