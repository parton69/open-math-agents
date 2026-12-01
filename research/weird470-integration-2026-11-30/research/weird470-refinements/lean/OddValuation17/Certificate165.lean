import OddValuation17.Certificate164

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1320 : Certificate := (P (P (P (P (P (P (P (P (S (State.search 45725 59520 89 3) chunk1319) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) D) (E (J 309 D) D)) D) (E (J 343 D) D)) (E (J 365 D) D)) D) (E (J 421 D) D)) (E (J 457 D) D)) D) (E (J 561 D) D)) D) D) D) (E (J 1155 D) D)) D) D) D)) D) (E (J 85 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 277 D) D)) D) D) D) D) D) D) (E (J 381 D) D)) D) (E (J 433 D) D)) (E (J 469 D) D)) D) (E (J 563 D) D)) (E (J 631 D) D)) D) (E (J 847 D) D)) D) D) D) (E (J 3805 D) D)) D)) D)) D) D) (E (J 95 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 357 D) D)) D) (E (J 389 D) D)) D) D) D) D) D) D) (E (J 625 D) D)) D) (E (J 783 D) D)) (E (J 903 D) D)) D) (E (J 1337 D) D)) (E (J 1795 D) D)) D) (E (J 6547 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1320 : (State.search 45725 59520 73 3).Closed :=
  checkCertificate_sound cert_chunk1320 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1321 : Certificate := (P (P (P (P (P (P (S (State.search 775 992 71 4) chunk1314) D) (E (P (S (State.search 51925 67456 71 3) chunk1316) D) D)) D) D) (E (P (P (P (P (P (S (State.search 47275 61504 73 3) chunk1318) (E (J 93 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 365 D) D)) D) D) D) D) D) D) (E (J 567 D) D)) D) (E (J 693 D) D)) (E (J 785 D) D)) D) (E (J 1095 D) D)) (E (J 1383 D) D)) D) (E (J 3137 D) D)) D)) D)) D) (E (J 101 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 467 D) D)) D) (E (J 525 D) D)) D) D) D) D) D) D) (E (J 1069 D) D)) D) (E (J 1629 D) D)) (E (J 2251 D) D)) D) (E (J 11835 D) D))) D)) D) D) D)) (E (P (P (P (P (P (P (S (State.search 45725 59520 73 3) chunk1320) (E (J 99 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 413 D) D)) D) (E (J 457 D) D)) D) D) D) D) D) D) (E (J 821 D) D)) D) (E (J 1115 D) D)) (E (J 1377 D) D)) D) (E (J 2727 D) D)) (E (J 5671 D) D))) D)) D) (E (J 107 (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 627 D) D)) D) (E (J 737 D) D)) D) D) D) D) D) D) (E (J 2569 D) D)) D) (E (J 14855 D) D))) D)) D) D) (E (J 127 (P (P (P (P (P (P D (E (J 1707 D) D)) (E (J 2075 D) D)) D) D) (E (J 6677 D) D)) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1321 : (State.search 775 992 59 4).Closed :=
  checkCertificate_sound cert_chunk1321 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1322 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P (P D D) D) D)) D) (E (P (P (P (P D D) D) (E (J 239 D) D)) D) D)) (E (P (P (P (P (P (P D D) D) D) (E (J 249 D) D)) D) (E (J 271 D) D)) D)) D) (E (P (P (P (P (P (P (P (P D D) D) D) (E (J 273 D) D)) D) (E (J 299 D) D)) (E (J 315 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 287 D) D)) D) (E (J 317 D) D)) (E (J 335 D) D)) D) (E (J 381 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 327 D) D)) D) (E (J 365 D) D)) (E (J 389 D) D)) D) (E (J 451 D) D)) (E (J 495 D) D)) D) D)) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 321 D) D)) D) D) D) D) D) D) (E (J 465 D) D)) D) (E (J 547 D) D)) (E (J 605 D) D)) D) (E (J 771 D) D)) (E (J 905 D) D)) D) (E (J 1427 D) D)) D) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1322 : (State.search 41075 53568 89 3).Closed :=
  checkCertificate_sound cert_chunk1322 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1323 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (S (State.search 41075 53568 89 3) chunk1322) D) D) (E (J 97 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 433 D) D)) D) D) D) D) D) D) (E (J 745 D) D)) D) (E (J 979 D) D)) (E (J 1175 D) D)) D) (E (J 2033 D) D)) (E (J 3317 D) D)) D)) D)) D) (E (J 103 (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 513 D) D)) D) (E (J 585 D) D)) D) D) D) D) D) D) (E (J 1351 D) D)) D) (E (J 2389 D) D)) (E (J 4021 D) D)) D)) D)) D) D) (E (J 115 (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 1087 D) D)) D) (E (J 1467 D) D)) D) D) D) D) D)) D)) (E (J 121 (P (P (P (P (P (P (P (P D (E (J 1147 D) D)) D) D) (E (J 1855 D) D)) D) (E (J 3327 D) D)) D) D)) D)) D) (E (J 135 (P (P D (E (J 6835 D) D)) (E (J 23795 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1323 : (State.search 41075 53568 67 3).Closed :=
  checkCertificate_sound cert_chunk1323 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1324 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) D) D) D) D)) D) (E (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 547 D) D)) D) D)) (E (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 603 D) D)) D) (E (J 749 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) D) (E (J 771 D) D)) D) (E (J 1025 D) D)) (E (J 1243 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) D) (E (J 903 D) D)) D) (E (J 1275 D) D)) (E (J 1629 D) D)) D) (E (J 3931 D) D)) D)) D) (E (J 103 (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 599 D) D)) D) D) D) D) D) D) (E (J 1425 D) D)) D) (E (J 2633 D) D)) (E (J 4769 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1324 : (State.search 36425 47616 97 3).Closed :=
  checkCertificate_sound cert_chunk1324 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1325 : Certificate := (P (P (P (P (P (P (P (P (S (State.search 775 992 59 4) chunk1321) D) D) (E (P (P (P (P (P (P (S (State.search 41075 53568 67 3) chunk1323) D) D) (E (J 169 D) D)) (E (J 187 D) D)) D) D) D)) D) D) (E (J 49 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 36425 47616 97 3) chunk1324) D) D) D) (E (J 115 (P (P (P (P (P (P (P (P D (E (J 1009 D) D)) D) (E (J 1329 D) D)) D) D) D) D) D)) D)) D) D) (E (J 127 (P (P (P (P D D) D) (E (J 5325 D) D)) D)) D)) D) (E (J 137 D) D)) D) D) (E (J 161 D) D)) (E (J 171 D) D)) D) (E (J 201 D) D)) D) D) (E (J 283 D) D)) (E (J 337 D) D)) D) D) (E (J 927 D) D)) D)) D)) D) (E (J 55 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (P (P (P (P (P (P D D) D) D) D) D) D) D)) D) (E (J 113 (P (P (P (P (P (P (P D (E (J 1167 D) D)) D) D) D) D) D) D)) D)) (E (J 115 (P (P (P (P (P (P D (E (J 1455 D) D)) D) D) D) D) D)) D)) D) (E (J 121 (P (P (P (P D D) (E (J 3053 D) D)) D) D)) D)) (E (J 123 (P (P (P D D) (E (J 7299 D) D)) D)) D)) D) (E (J 131 D) D)) D) D) D) (E (J 149 D) D)) D) D) (E (J 169 D) D)) D) (E (J 189 D) D)) D) D) (E (J 235 D) D)) (E (J 259 D) D)) D) (E (J 329 D) D)) D) D) (E (J 635 D) D)) (E (J 973 D) D)) D)) (E (J 57 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1325 : (State.search 775 992 43 4).Closed :=
  checkCertificate_sound cert_chunk1325 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1326 : Certificate := (P (P (P (S (State.search 775 992 43 4) chunk1325) (E (J 59 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 125 (P D (E (J 14155 D) D))) D)) D) (E (J 131 D) D)) (E (J 133 D) D)) D) (E (J 141 D) D)) (E (J 145 D) D)) D) (E (J 153 D) D)) D) D) D) (E (J 179 D) D)) D) D) (E (J 209 D) D)) D) (E (J 239 D) D)) D) D) (E (J 319 D) D)) (E (J 363 D) D)) D) (E (J 523 D) D)) D) D) (E (J 2153 D) D))) (E (J 61 D) D))) D) (E (J 69 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) D) (E (J 185 D) D)) D) (E (J 197 D) D)) (E (J 205 D) D)) D) (E (J 221 D) D)) (E (J 231 D) D)) D) (E (J 255 D) D)) D) D) D) (E (J 335 D) D)) D) D) (E (J 457 D) D)) D) (E (J 633 D) D)) D) D) (E (J 1823 D) D)) (E (J 5969 D) D))) (E (J 73 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1326 : (State.search 775 992 37 4).Closed :=
  checkCertificate_sound cert_chunk1326 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1327 : Certificate := (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) D) (E (P (P (P (P (P (P D (E (P D (E (J 125 D) D)) D)) D) (E (P (P (P (P D D) (E (J 131 D) D)) (E (J 135 D) D)) D) D)) D) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P (P D (E (J 133 D) D)) D) (E (J 139 D) D)) D)) D) (E (P (P (P (P (P D (E (J 139 D) D)) D) (E (J 147 D) D)) (E (J 151 D) D)) D) D)) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 157 D) D)) (E (J 161 D) D)) D) (E (J 171 D) D)) (E (J 175 D) D)) D) (E (J 189 D) D)) D) D) D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D (E (J 139 D) D)) D) D)) (E (P (P (P D (E (J 143 D) D)) D) (E (J 151 D) D)) D)) D) (E (P (P (P (P (P (P D (E (J 149 D) D)) (E (J 153 D) D)) D) (E (J 161 D) D)) (E (J 167 D) D)) D) D)) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 163 D) D)) D) (E (J 173 D) D)) (E (J 177 D) D)) D) (E (J 189 D) D)) (E (J 197 D) D)) D) (E (J 215 D) D)) D) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 189 D) D)) D) (E (J 201 D) D)) (E (J 207 D) D)) D) (E (J 225 D) D)) (E (J 235 D) D)) D) (E (J 259 D) D)) D) D) D) (E (J 339 D) D)) D) D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1327 : (State.search 725 930 79 4).Closed :=
  checkCertificate_sound cert_chunk1327 _ (by decide +kernel)

end OddValuation17
