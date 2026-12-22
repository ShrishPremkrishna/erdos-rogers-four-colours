# Direct build against a prebuilt Mathlib, compiling only what changed.
#   make LEAN_PACKAGE_DIR=/path/to/.lake/packages
# Without a prebuilt Mathlib use `lake exe cache get && lake build`.
LEAN ?= $(shell command -v lean || echo $(HOME)/.elan/bin/lean)
OUT := .lake/direct
EMPTY :=
SPACE := $(EMPTY) $(EMPTY)
LIBS := $(subst $(SPACE),:,$(wildcard $(LEAN_PACKAGE_DIR)/*/.lake/build/lib/lean))
FLAGS := -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 $(if $(WERROR),-DwarningAsError=true)
MODULES := $(patsubst FourColours/%.lean,%,$(wildcard FourColours/*.lean))
o = $(patsubst %,$(OUT)/FourColours/%.olean,$(1))

all: $(call o,$(MODULES))
$(OUT)/FourColours/%.olean: FourColours/%.lean
	@test -n "$(LEAN_PACKAGE_DIR)" || { echo "set LEAN_PACKAGE_DIR"; exit 1; }
	@mkdir -p $(OUT)/FourColours
	@LEAN_PATH="$(OUT):$(LIBS)" "$(LEAN)" "+$$(cat lean-toolchain)" $(FLAGS) -o $@ $<
	@echo "built $*"

$(call o,Low): $(call o,Alteration Patterns Host)
$(call o,Orient): $(call o,Low)
$(call o,Count): $(call o,Orient)
$(call o,Main): $(call o,Count Statement)
$(call o,Audit): $(call o,Main)
.PHONY: all
