import OddValuation17.Certificate167

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1344 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (J 401 D) D)) (E (J 431 D) D)) D) D)) (E (P (P (P (P D (E (J 435 D) D)) (E (J 469 D) D)) D) (E (J 565 D) D)) D)) D) (E (P (P (P (P (P (P (P D D) (E (J 529 D) D)) (E (J 581 D) D)) D) (E (J 735 D) D)) (E (J 855 D) D)) D) D)) D) D) D) (E (J 97 (P (P (P (P (P (P (P (P D (E (J 771 D) D)) D) (E (J 1027 D) D)) (E (J 1245 D) D)) D) (E (J 2259 D) D)) (E (J 3969 D) D)) D)) D)) D) D) (E (J 107 (P (P (P (P D D) (E (J 2037 D) D)) D) (E (J 5925 D) D))) D)) D) (E (J 113 (P (P D D) D)) D)) D) D) (E (J 129 D) D)) (E (J 135 D) D)) D) (E (J 153 D) D)) D) D) (E (J 197 D) D)) (E (J 223 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1344 : (State.search 475 620 59 4).Closed :=
  checkCertificate_sound cert_chunk1344 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1345 : Certificate := (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (J 69 D) D)) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) (E (P (P (P D D) D) (E (J 81 D) D)) D)) D) D) (E (P (P (P (P (P (P (P D (E (J 85 D) D)) D) D) (E (J 97 D) D)) (E (J 103 D) D)) D) D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (J 81 D) D)) D) D) D)) (E (P (P (P (P D (E (J 85 D) D)) D) D) (E (J 97 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P D D) (E (J 103 D) D)) D) D) (E (J 121 D) D)) (E (J 129 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 121 D) D)) D) (E (J 135 D) D)) D) D) (E (J 169 D) D)) (E (J 187 D) D)) D) D) (E (J 293 D) D)) D) D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1345 : (State.search 125 156 43 5).Closed :=
  checkCertificate_sound cert_chunk1345 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1346 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 117 D) D)) D) D) D)) (E (P (P (P (P (P D D) (E (J 125 D) D)) D) D) (E (J 155 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P D (E (J 145 D) D)) D) (E (J 167 D) D)) D) D) (E (J 219 D) D)) (E (J 251 D) D)) D) D) D)) D) D) (E (J 53 (P (P (P (P (P (P (P (P (P (P D (E (J 207 D) D)) (E (J 225 D) D)) D) (E (J 277 D) D)) D) D) (E (J 461 D) D)) (E (J 619 D) D)) D) D)) D)) D) (E (J 59 (P (P (P (P (P (P (P (P D D) (E (J 347 D) D)) (E (J 399 D) D)) D) (E (J 599 D) D)) D) D) (E (J 4513 D) D))) D)) (E (J 63 (P (P (P (P (P (P (P D D) D) (E (J 563 D) D)) (E (J 719 D) D)) D) (E (J 1787 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1346 : (State.search 4625 5928 41 4).Closed :=
  checkCertificate_sound cert_chunk1346 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1347 : Certificate := (P (P (P (P (P (P (S (State.search 125 156 43 5) chunk1345) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (J 89 D) D)) D) D) D)) (E (P (P (P (P D (E (J 95 D) D)) D) D) (E (J 109 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P D D) (E (J 115 D) D)) D) D) (E (J 139 D) D)) (E (J 151 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 141 D) D)) D) (E (J 161 D) D)) D) D) (E (J 209 D) D)) (E (J 237 D) D)) D) D) (E (J 433 D) D)) D) D) D)) D) (E (J 51 (P (P (P (P (P (P (P (P (P (P (P D (E (J 183 D) D)) (E (J 195 D) D)) D) (E (J 235 D) D)) D) D) (E (J 357 D) D)) (E (J 443 D) D)) D) D) (E (J 2771 D) D))) D)) D)) D) (E (P (S (State.search 4625 5928 41 4) chunk1346) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P (P D (E (J 177 D) D)) D) D)) D) D) (E (P (P (P (P (P (P D (E (J 219 D) D)) (E (J 239 D) D)) D) (E (J 301 D) D)) D) D) D)) (E (P (P (P (P (P (P (P D (E (J 249 D) D)) (E (J 277 D) D)) D) (E (J 359 D) D)) D) D) (E (J 755 D) D)) D)) D) D) (E (J 63 (P (P (P (P (P (P D D) (E (J 477 D) D)) (E (J 583 D) D)) D) (E (J 1129 D) D)) D)) D)) D) D) (E (J 73 (P (P D D) D)) D)) D) (E (J 87 D) D)) (E (J 95 D) D)) D) (E (J 127 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1347 : (State.search 125 156 31 5).Closed :=
  checkCertificate_sound cert_chunk1347 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1348 : Certificate := (P (P (P (P (S (State.search 125 156 31 5) chunk1347) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D (E (J 289 D) D)) D) D)) D) D) (E (P (P (P (P (P (P D (E (J 421 D) D)) (E (J 501 D) D)) D) (E (J 859 D) D)) D) D) D)) (E (J 63 (P (P (P (P (P (P D D) (E (J 547 D) D)) (E (J 691 D) D)) D) (E (J 1621 D) D)) D)) D)) D) D) (E (J 73 (P (P D D) D)) D)) D) D) (E (J 87 D) D)) D) (E (J 107 D) D)) (E (J 121 D) D)) D) (E (J 179 D) D)) D) D) (E (J 2041 D) D)) (E (J 31 (P D D)) D))) D) D) (E (J 41 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 99 D) D)) (E (J 103 D) D)) D) (E (J 113 D) D)) D) D) (E (J 135 D) D)) (E (J 147 D) D)) D) D) (E (J 203 D) D)) D) D) (E (J 395 D) D)) D) (E (J 1691 D) D))) (E (J 45 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1348 : (State.search 125 156 23 5).Closed :=
  checkCertificate_sound cert_chunk1348 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1349 : Certificate := (E (J 13 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (J 55 D) D)) D)) D) (E (P (P (P (P (P D (E (J 57 D) D)) D) (E (J 65 D) D)) (E (J 69 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P D (E (J 81 D) D)) D) (E (J 97 D) D)) (E (J 109 D) D)) D) (E (J 153 D) D)) D) D) D)) (E (J 31 (P (P (P (P (P (P (P (P (P D D) (E (J 99 D) D)) D) (E (J 125 D) D)) (E (J 145 D) D)) D) (E (J 231 D) D)) D) D)) D)) D) D) (E (J 43 (P (P (P (P D D) D) (E (J 801 D) D)) D)) (E (J 47 D) D))) D) (E (J 73 D) (E (J 89 D) D))) (E (J 129 D) (E (J 223 D) D))) D)) (E (J 13 (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (J 31 (P (P D D) D)) D)) D) D) (E (J 43 D) D)) D) (E (J 73 D) D)) (E (J 133 D) (E (J 237 D) D))) D)) (E (J 13 (P (P (P (P (P D (E (J 43 D) D)) D) (E (J 73 D) D)) (E (J 133 D) D)) D)) (E (J 13 (P (P D (E (J 133 D) D)) D)) (E (J 13 D) (E (J 13 D) D))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1349 : (State.power 1 1 5 4 5).Closed :=
  checkCertificate_sound cert_chunk1349 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1350 : Certificate := (E (J 7 (P (S (State.search 5 6 11 5) chunk1261) D)) (E (J 13 (P (P (P (P (S (State.search 25 31 23 5) chunk1343) D) (E (J 45 (P (P (P (P (P (P (S (State.search 475 620 59 4) chunk1344) D) D) (E (J 385 D) D)) D) D) (E (J 4463 D) D))) (E (J 53 (P (P D D) D)) (E (J 53 D) D)))) (E (J 63 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 157 D) D)) (E (J 163 D) D)) D) (E (J 173 D) D)) (E (J 179 D) D)) D) (E (J 193 D) D)) D) D) D) (E (J 235 D) D)) D) D) (E (J 289 D) D)) D) (E (J 351 D) D)) D) D) (E (J 553 D) D)) (E (J 699 D) D)) D) (E (J 1673 D) D)) D)) (E (J 81 D) (E (J 83 D) D)))) D)) (E (J 13 (P (P (P (P (S (State.search 125 156 23 5) chunk1348) D) (E (J 65 (P (P (P (P (P D D) (E (J 805 D) D)) (E (J 1161 D) D)) D) (E (J 31815 D) D))) (E (J 81 D) (E (J 81 D) D)))) (E (J 109 D) (E (J 173 D) (E (J 179 D) D)))) D)) (S (State.power 1 1 5 4 5) chunk1349))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1350 : (State.power 1 1 5 1 5).Closed :=
  checkCertificate_sound cert_chunk1350 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1351 : Certificate := (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D D) (E (J 53 D) D)) D) D)) (E (P (P (P (P (P D D) D) (E (J 57 D) D)) D) (E (J 65 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P D D) (E (J 57 D) D)) D) D) (E (J 67 D) D)) D) (E (J 77 D) D)) (E (J 85 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 69 D) D)) (E (J 71 D) D)) D) D) (E (J 81 D) D)) D) D) (E (J 101 D) D)) D) (E (J 127 D) D)) (E (J 149 D) D)) D) (E (J 241 D) (E (J 291 D) D))) D) D) (E (J 33 (P (P (P (P D (E (J 175 D) D)) D) (E (J 319 D) D)) D)) D))) (E (J 33 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 71 D) D)) D) D) (E (J 81 D) D)) (E (J 83 D) D)) D) D) (E (J 99 D) D)) D) D) (E (J 131 D) D)) D) (E (J 175 D) D)) (E (J 219 D) D)) D) (E (J 501 D) (E (J 779 D) D))) D)) (E (J 35 (P (P (P (P D (E (J 221 D) D)) (E (J 293 D) D)) D) (E (J 1185 D) D))) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1351 : (State.search 96577 120960 29 3).Closed :=
  checkCertificate_sound cert_chunk1351 _ (by decide +kernel)

end OddValuation17
