import OddValuation17.Certificate113

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk912 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P D (E (J 131 D) D)) D) (E (J 143 D) D)) D) D) D)) (E (P (P (P (P (P (P (P D D) (E (J 139 D) D)) D) (E (J 151 D) D)) D) D) (E (J 179 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 157 D) D)) D) (E (J 173 D) D)) D) D) (E (J 209 D) D)) (E (J 229 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 173 D) D)) D) D) (E (J 203 D) D)) D) (E (J 231 D) D)) D) D) (E (J 303 D) D)) (E (J 341 D) D)) D) (E (J 477 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 193 D) D)) D) D) (E (J 227 D) D)) D) (E (J 263 D) D)) D) D) (E (J 361 D) D)) (E (J 419 D) D)) D) (E (J 645 D) D)) D) D) (E (J 9603 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk912 : (State.search 164983 212800 59 3).Closed :=
  checkCertificate_sound cert_chunk912 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk913 : Certificate := (P (P (P (P (P (S (State.search 4459 5600 47 4) chunk909) D) (E (P (P (P (P (S (State.search 191737 246400 53 3) chunk910) D) D) (E (J 61 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 215 D) D)) D) D) (E (J 261 D) D)) D) (E (J 311 D) D)) D) D) (E (J 455 D) D)) (E (J 551 D) D)) D) (E (J 1017 D) D)) D) D)) D)) D) D)) (E (P (P (P (P (P (S (State.search 182819 235200 53 3) chunk911) D) D) (E (J 67 (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 283 D) D)) D) D) (E (J 369 D) D)) D) (E (J 473 D) D)) D) D) (E (J 923 D) D)) (E (J 1423 D) D)) D)) D)) D) (E (J 77 (P (P (P (P (P (P (P (P (P (P D (E (J 401 D) D)) D) D) D) (E (J 633 D) D)) D) D) (E (J 1287 D) D)) D) (E (J 5741 D) D))) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (S (State.search 164983 212800 59 3) chunk912) D) D) (E (J 67 (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 301 D) D)) D) D) (E (J 399 D) D)) D) (E (J 525 D) D)) D) D) (E (J 1143 D) D)) (E (J 2027 D) D)) D)) D)) D) D) (E (J 81 (P (P (P (P (P (P (P (P D (E (J 537 D) D)) D) D) D) (E (J 1057 D) D)) D) D) (E (J 7033 D) D))) D)) D) (E (J 97 (P (P D (E (J 3031 D) D)) D)) D)) (E (J 109 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk913 : (State.search 4459 5600 37 4).Closed :=
  checkCertificate_sound cert_chunk913 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk914 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) (E (P (P (P (P D D) D) (E (J 283 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P D (E (J 301 D) D)) D) D) (E (J 397 D) D)) D) (E (J 523 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 341 D) D)) D) D) (E (J 469 D) D)) D) (E (J 655 D) D)) D) D) (E (J 2001 D) D)) D)) D) (E (J 73 (P (P (P (P (P (P (P (P (P D D) (E (J 475 D) D)) D) D) (E (J 769 D) D)) D) (E (J 1433 D) D)) D) D)) D)) D) D) (E (J 83 (P (P (P (P (P (P D D) D) D) (E (J 1521 D) D)) D) D)) D)) (E (J 87 (P (P (P (P D D) D) D) (E (J 9017 D) D))) D)) D) D) (E (J 105 D) D)) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk914 : (State.search 138229 179200 49 3).Closed :=
  checkCertificate_sound cert_chunk914 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk915 : Certificate := (P (P (P (P (P (S (State.search 4459 5600 37 4) chunk913) D) D) (E (J 35 (P (P (P (P (P (P (S (State.search 138229 179200 49 3) chunk914) (E (J 141 D) D)) D) (E (J 195 D) D)) (E (J 249 D) D)) D) (E (J 701 D) D))) (E (J 35 D) D))) (E (J 37 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) D) (E (P (P (P (P (P D (E (J 457 D) D)) D) D) (E (J 723 D) D)) D) D)) D) D) (E (J 79 (P (P (P (P (P (P D D) (E (J 861 D) D)) D) D) (E (J 2803 D) D)) D)) D)) (E (J 83 (P (P (P (P (P D D) D) (E (J 1283 D) D)) D) D)) D)) D) (E (J 89 (P (P D D) D)) D)) D) D) (E (J 101 D) D)) (E (J 109 D) D)) D) D) (E (J 137 D) D)) D) D) (E (J 203 D) D)) D) (E (J 337 D) D)) (E (J 541 D) D)) D)) (E (J 39 D) D))) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk915 : (State.search 4459 5600 27 4).Closed :=
  checkCertificate_sound cert_chunk915 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk916 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) (E (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P D (E (P D (E (J 47 D) D)) D)) D) (E (P (P (P (P (P D (E (J 49 D) D)) D) (E (J 53 D) D)) (E (J 57 D) D)) D) D)) D) D) D)) D)) D) D) (S (State.power 343 400 23 1 4) chunk892)) D) (E (P (S (State.search 6517 8000 23 4) chunk898) D) (E (P (P (P (P (P (P D (E (P (P D D) D) D)) (E (P (P (P D D) D) (E (J 69 D) D)) D)) D) D) (E (J 25 (P (P (P (P (P (P D (E (J 91 D) D)) D) D) (E (J 173 D) D)) (E (J 279 D) D)) D)) D)) D) D))) (S (State.power 343 400 17 1 4) chunk907)) D) (E (J 15 (P (P (P (P (P (S (State.search 4459 5600 27 4) chunk915) D) (E (J 57 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 163 D) D)) D) D) (E (J 187 D) D)) D) (E (J 211 D) D)) D) D) (E (J 271 D) D)) (E (J 303 D) D)) D) (E (J 405 D) D)) D) D) (E (J 979 D) D)) (E (J 2111 D) D))) (E (J 63 D) D))) D) (E (J 115 D) (E (J 167 D) D))) (E (J 371 D) D))) (E (J 17 (P (P (P (P (P (P (P (P (P (P D (E (P (P D (E (J 277 D) D)) D) D)) D) D) (E (J 43 D) D)) (E (J 47 D) D)) D) D) (E (J 83 D) D)) D) (E (J 325 D) (E (J 2275 D) D)))) (E (J 17 (P (P D D) (E (J 377 D) D))) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk916 : (State.search 343 400 13 5).Closed :=
  checkCertificate_sound cert_chunk916 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk917 : Certificate := (P (P (P (P (P (P (P (P (P D D) (E (P (P D (E (P D (E (J 221 D) D)) D)) D) D)) D) D) (E (P (P (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (J 323 D) D)) D)) D) (E (P (P (P (P (P D D) D) (E (J 443 D) D)) (E (J 533 D) D)) D) D)) D) D) D)) (E (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P (P D D) D) (E (J 393 D) D)) D)) D) (E (P (P (P (P (P (P D (E (J 365 D) D)) D) D) (E (J 585 D) D)) (E (J 753 D) D)) D) D)) D) D) (E (J 71 (P (P (P (P (P D D) (E (J 775 D) D)) D) D) (E (J 3797 D) D))) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (J 485 D) D)) D) D) D)) (E (P (P (P (P D (E (J 595 D) D)) D) D) (E (J 1531 D) D)) D)) D) (E (J 73 (P (P (P (P D D) (E (J 1175 D) D)) D) D)) D)) D) D) (E (J 81 (P D (E (J 128893 D) D))) D)) (E (J 85 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk917 : (State.search 3773 4800 53 4).Closed :=
  checkCertificate_sound cert_chunk917 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk918 : Certificate := (P (P (P (P (P (P (S (State.search 3773 4800 53 4) chunk917) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 79 (P D D)) D)) (E (J 83 D) D)) D) (E (J 89 D) D)) D) D) (E (J 103 D) D)) (E (J 109 D) D)) D) D) (E (J 137 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 87 D) D)) D) D) (E (J 95 D) D)) (E (J 99 D) D)) D) (E (J 109 D) D)) D) D) (E (J 129 D) D)) (E (J 139 D) D)) D) D) (E (J 189 D) D)) D) D) (E (J 345 D) D)) D) D)) (E (J 43 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 95 D) D)) D) D) (E (J 107 D) D)) (E (J 111 D) D)) D) (E (J 123 D) D)) D) D) (E (J 151 D) D)) (E (J 165 D) D)) D) D) (E (J 239 D) D)) D) D) (E (J 559 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk918 : (State.search 3773 4800 41 4).Closed :=
  checkCertificate_sound cert_chunk918 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk919 : Certificate := (E (J 19 (P (P (P (P (P (P (P (P (P (P (S (State.search 3773 4800 41 4) chunk918) D) (E (J 47 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 119 D) D)) D) (E (J 129 D) D)) D) D) (E (J 149 D) D)) (E (J 157 D) D)) D) (E (J 181 D) D)) D) D) (E (J 249 D) D)) (E (J 287 D) D)) D) D) (E (J 633 D) D)) D) D)) D)) D) D) (E (J 65 (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 309 D) D)) D) (E (J 381 D) D)) D) D) (E (J 631 D) D)) (E (J 831 D) D)) D) (E (J 2681 D) D))) (E (J 69 D) D))) (E (J 75 (P (P (P (P (P (P (P D (E (J 535 D) D)) D) D) (E (J 943 D) D)) D) (E (J 2191 D) D)) D)) (E (J 83 D) D))) D) D) (E (J 227 D) (E (J 389 D) D))) D)) (E (J 23 (P (P (P (P (P (P (P (P (P D (E (J 63 D) D)) D) (E (J 77 D) D)) D) D) (E (J 129 D) D)) (E (J 181 D) D)) D) D)) (E (J 25 D) (E (J 25 D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk919 : (State.power 343 400 11 1 4).Closed :=
  checkCertificate_sound cert_chunk919 _ (by decide +kernel)

end OddValuation17
