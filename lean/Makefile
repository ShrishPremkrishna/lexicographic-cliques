# Direct build against a prebuilt Mathlib, compiling only what changed.
#   make -j2 LEAN_PACKAGE_DIR=/path/to/.lake/packages
# Without a prebuilt Mathlib use `lake exe cache get && lake build`.
LEAN ?= $(shell command -v lean || echo $(HOME)/.elan/bin/lean)
OUT := .lake/direct
EMPTY :=
SPACE := $(EMPTY) $(EMPTY)
LIBS := $(subst $(SPACE),:,$(wildcard $(LEAN_PACKAGE_DIR)/*/.lake/build/lib/lean))
FLAGS := -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 $(if $(WERROR),-DwarningAsError=true)
SOURCES := $(wildcard LexicographicCliques/*.lean ErdosHajnal/*.lean ErdosHajnal/Construction/*.lean)
e = $(patsubst %,$(OUT)/ErdosHajnal/%.olean,$(1))
l = $(patsubst %,$(OUT)/LexicographicCliques/%.olean,$(1))

all: $(SOURCES:%.lean=$(OUT)/%.olean)
$(OUT)/%.olean: %.lean
	@test -n "$(LEAN_PACKAGE_DIR)" || { echo "set LEAN_PACKAGE_DIR"; exit 1; }
	@mkdir -p $(@D)
	@LEAN_PATH="$(OUT):$(LIBS)" "$(LEAN)" "+$$(cat lean-toolchain)" $(FLAGS) -o $@ $<
	@echo "built $*"
$(call e,Construction/Words): $(call e,Construction/Counting)
$(call e,Construction/Comparison): $(call e,Construction/Dependency)
$(call e,Construction/Extraction): $(call e,Construction/Spread Construction/Words)
$(call e,ConstructionProof): $(call e,ConstructionStatement Construction/Comparison Construction/Extraction Construction/Roles)
$(call l,Cliques): $(call l,Statement) $(call e,ConstructionProof)
$(call l,Hypergraphs): $(call l,Cliques)
$(call l,RemarksStatement): $(call l,Statement)
$(call l,Remarks): $(call l,Hypergraphs RemarksStatement)
$(call l,RemarksAudit): $(call l,Remarks Audit)
$(call l,Audit): $(call l,Hypergraphs)
.PHONY: all
