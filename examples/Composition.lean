-- Adapted from Kyle Miller's informalization talks (see README).
-- Explicit point arguments let us write "hg _ _ h" without Mathlib.
def injective {A B : Type} (f : A → B) : Prop :=
  ∀ x y, f x = f y → x = y

theorem inj_comp {α β γ : Type} {f : α → β} {g : β → γ}
    (hf : injective f) (hg : injective g) : injective (g ∘ f) := by
  intros x y h
  have key : f x = f y := by
    exact hg _ _ h
  exact hf x y key
