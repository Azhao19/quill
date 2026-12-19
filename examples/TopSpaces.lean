import Mathlib.Topology.Continuous

-- This import also exposes the actual Mathlib theorems Continuous.comp,
-- IsOpen.preimage and IsOpen.inter to Quill's exporter.
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem open_preimage_comp (f : X → Y) (g : Y → Z) (hf : Continuous f)
    (hg : Continuous g) (U : Set Z) (hU : IsOpen U) :
    IsOpen ((g ∘ f) ⁻¹' U) :=
  hU.preimage (hg.comp hf)

theorem preimage_inter (f : X → Y) (hf : Continuous f) (U V : Set Y)
    (hU : IsOpen U) (hV : IsOpen V) : IsOpen (f ⁻¹' (U ∩ V)) :=
  (hU.inter hV).preimage hf

theorem continuous_surj_comp (f : X → Y) (g : Y → Z) (hf : Continuous f)
    (hg : Continuous g) (sf : Function.Surjective f) (sg : Function.Surjective g) :
    Continuous (g ∘ f) ∧ Function.Surjective (g ∘ f) :=
  ⟨hg.comp hf, sg.comp sf⟩
