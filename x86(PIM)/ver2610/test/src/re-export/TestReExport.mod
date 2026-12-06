MODULE TestReExport;
FROM InOut IMPORT WriteString, WriteLn;
IMPORT FruitDrinkCereal;
VAR
  f : Fruit.Fruit;
  d : Drink.Drink;
  c : Cereal.Cereal;
BEGIN
  WriteString("*** Re-Export test ***"); WriteLn;
  f := Fruit.Apple;
  d := Drink.Coffee;
  c := Cereal.Wheat;
  IF (f = Fruit.Apple) AND (d = Drink.Coffee) AND (c = Cereal.Wheat) THEN
    WriteString(" passed.")
  ELSE
    WriteString(" failed.")
  END;
  WriteLn;
END TestReExport.
