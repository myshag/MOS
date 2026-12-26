# Сборка и проверка эталонных модулей. Модули перечисляются в порядке зависимостей.
OBC = obc -rsb
BUILD = build

.PHONY: all test clean

all: test $(BUILD)/rpn

$(BUILD):
	mkdir -p $(BUILD)

$(BUILD)/rpn: IntMath.m IntStack.m Rpn.m RpnMain.m | $(BUILD)
	cd $(BUILD) && $(OBC) -o rpn $(addprefix ../,$^)

$(BUILD)/IntMathTest: IntMath.m IntMathTest.m | $(BUILD)
	cd $(BUILD) && $(OBC) -o IntMathTest $(addprefix ../,$^)

$(BUILD)/IntStackTest: IntStack.m IntStackTest.m | $(BUILD)
	cd $(BUILD) && $(OBC) -o IntStackTest $(addprefix ../,$^)

$(BUILD)/RpnTest: IntMath.m IntStack.m Rpn.m RpnTest.m | $(BUILD)
	cd $(BUILD) && $(OBC) -o RpnTest $(addprefix ../,$^)

$(BUILD)/IdGenTest: IdGen.m IdGenTest.m | $(BUILD)
	cd $(BUILD) && $(OBC) -o IdGenTest $(addprefix ../,$^)

test: $(BUILD)/IntMathTest $(BUILD)/IntStackTest $(BUILD)/RpnTest $(BUILD)/IdGenTest
	$(BUILD)/IntMathTest
	$(BUILD)/IntStackTest
	$(BUILD)/RpnTest
	$(BUILD)/IdGenTest

clean:
	rm -rf $(BUILD)
