import OddValuation17.Certificate180

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1448 : Certificate := (P (P (P (S (State.search 3451 4320 47 4) chunk1445) D) (E (P (P (P (P (S (State.search 148393 190080 53 3) chunk1446) D) D) (E (J 51 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 109 D) D)) D) (E (J 113 D) D)) D) D) D) (E (J 127 D) D)) D) D) (E (J 141 D) D)) D) (E (J 155 D) D)) D) D) (E (J 183 D) D)) (E (J 197 D) D)) D) (E (J 235 D) D)) D) D) (E (J 359 D) D)) (E (J 445 D) D)) D) D) (E (J 2811 D) D))) D)) D) D)) (E (P (P (P (P (P (S (State.search 141491 181440 53 3) chunk1447) D) D) (E (J 55 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 121 D) D)) (E (J 123 D) D)) D) (E (J 129 D) D)) D) D) D) (E (J 147 D) D)) D) D) (E (J 167 D) D)) D) (E (J 187 D) D)) D) D) (E (J 231 D) D)) (E (J 253 D) D)) D) (E (J 319 D) D)) D) D) (E (J 595 D) D)) (E (J 883 D) D)) D)) D)) D) (E (J 61 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 149 D) D)) D) (E (J 157 D) D)) (E (J 163 D) D)) D) (E (J 173 D) D)) D) D) D) (E (J 207 D) D)) D) D) (E (J 247 D) D)) D) (E (J 291 D) D)) D) D) (E (J 417 D) D)) (E (J 495 D) D)) D) (E (J 841 D) D)) D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1448 : (State.search 3451 4320 41 4).Closed :=
  checkCertificate_sound cert_chunk1448 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1449 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D (E (P (P D (E D D)) D) D)) D) D) (E (P (P (P (P (P (P (P D D) D) (E (J 91 D) D)) D) (E (J 97 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P D D) D) (E (J 95 D) D)) D) (E (J 101 D) D)) D) D) (E (J 113 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 95 D) D)) D) D) (E (J 103 D) D)) D) (E (J 111 D) D)) D) D) (E (J 125 D) D)) (E (J 131 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 101 D) D)) D) D) D) (E (J 111 D) D)) D) D) (E (J 121 D) D)) D) (E (J 131 D) D)) D) D) (E (J 153 D) D)) (E (J 161 D) D)) D) (E (J 187 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 107 D) D)) D) D) D) (E (J 117 D) D)) D) D) (E (J 131 D) D)) D) (E (J 141 D) D)) D) D) (E (J 165 D) D)) (E (J 177 D) D)) D) (E (J 207 D) D)) D) D) (E (J 297 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1449 : (State.search 127687 164160 59 3).Closed :=
  checkCertificate_sound cert_chunk1449 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1450 : Certificate := (P (P (P (P (P (P (P (P (S (State.search 127687 164160 59 3) chunk1449) D) D) (E (J 55 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 123 D) D)) (E (J 127 D) D)) D) (E (J 133 D) D)) D) D) D) (E (J 153 D) D)) D) D) (E (J 173 D) D)) D) (E (J 193 D) D)) D) D) (E (J 241 D) D)) (E (J 267 D) D)) D) (E (J 343 D) D)) D) D) (E (J 679 D) D)) (E (J 1083 D) D)) D)) D)) D) D) (E (J 63 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 165 D) D)) D) (E (J 175 D) D)) (E (J 181 D) D)) D) (E (J 195 D) D)) D) D) D) (E (J 237 D) D)) D) D) (E (J 295 D) D)) D) (E (J 357 D) D)) D) D) (E (J 567 D) D)) (E (J 723 D) D)) D) (E (J 1805 D) D)) D)) D)) D) (E (J 73 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 233 D) D)) (E (J 241 D) D)) D) (E (J 265 D) D)) (E (J 279 D) D)) D) (E (J 315 D) D)) D) D) D) (E (J 443 D) D)) D) D) (E (J 685 D) D)) D) (E (J 1171 D) D)) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1450 : (State.search 127687 164160 43 3).Closed :=
  checkCertificate_sound cert_chunk1450 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1451 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P D D) D) (E (J 121 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P D D) D) D) (E (J 131 D) D)) D) D) (E (J 147 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 133 D) D)) D) D) D) (E (J 151 D) D)) D) D) (E (J 173 D) D)) D) (E (J 193 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 141 D) D)) D) D) D) (E (J 161 D) D)) D) D) (E (J 185 D) D)) D) (E (J 209 D) D)) D) D) (E (J 267 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 149 D) D)) D) (E (J 159 D) D)) D) D) D) (E (J 187 D) D)) D) D) (E (J 219 D) D)) D) (E (J 253 D) D)) D) D) (E (J 341 D) D)) (E (J 393 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1451 : (State.search 106981 138240 67 3).Closed :=
  checkCertificate_sound cert_chunk1451 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1452 : Certificate := (P (P (P (P (P (P (P (S (State.search 106981 138240 67 3) chunk1451) D) D) (E (J 65 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 185 D) D)) (E (J 191 D) D)) D) (E (J 207 D) D)) D) D) D) (E (J 255 D) D)) D) D) (E (J 321 D) D)) D) (E (J 399 D) D)) D) D) (E (J 677 D) D)) (E (J 913 D) D)) D) (E (J 3753 D) D))) D)) (E (J 67 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 205 D) D)) (E (J 213 D) D)) D) (E (J 233 D) D)) D) D) D) (E (J 297 D) D)) D) D) (E (J 391 D) D)) D) (E (J 511 D) D)) D) D) (E (J 1075 D) D)) (E (J 1823 D) D)) D)) D)) D) D) (E (J 77 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 283 D) D)) (E (J 299 D) D)) D) (E (J 335 D) D)) (E (J 357 D) D)) D) (E (J 417 D) D)) D) D) D) (E (J 677 D) D)) D) D) (E (J 1483 D) D)) D) (E (J 14063 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1452 : (State.search 106981 138240 53 3).Closed :=
  checkCertificate_sound cert_chunk1452 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1453 : Certificate := (P (P (P (P (S (State.search 119 144 37 5) chunk1439) D) D) (E (P (P (P (P (S (State.search 3689 4608 41 4) chunk1442) D) (E (P (P (S (State.search 136493 175104 43 3) chunk1444) (E (J 67 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 187 D) D)) (E (J 193 D) D)) D) (E (J 207 D) D)) (E (J 215 D) D)) D) (E (J 237 D) D)) D) D) D) (E (J 303 D) D)) D) D) (E (J 399 D) D)) D) (E (J 527 D) D)) D) D) (E (J 1147 D) D)) (E (J 2033 D) D)) D)) D)) D) D)) D) D) (E (P D D) D))) (E (P (P (P (P (P (S (State.search 3451 4320 41 4) chunk1448) D) (E (P (P (S (State.search 127687 164160 43 3) chunk1450) (E (J 79 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 313 D) D)) (E (J 331 D) D)) D) (E (J 375 D) D)) (E (J 403 D) D)) D) (E (J 483 D) D)) D) D) D) (E (J 867 D) D)) D) D) (E (J 2867 D) D)) D)) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (S (State.search 106981 138240 53 3) chunk1452) D) D) (E (J 95 (P (P (P (P (P (P (P (P (P D (E (J 677 D) D)) D) (E (J 865 D) D)) (E (J 1013 D) D)) D) (E (J 1595 D) D)) (E (J 2291 D) D)) D) (E (J 31139 D) D))) D)) D) (E (J 119 D) D)) (E (J 137 D) D)) D) (E (J 213 D) D)) D) D) (E (P (P D D) D) D))) (E (P (P D D) (E (P (P (P D (E (J 283 D) D)) D) D) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1453 : (State.search 119 144 29 5).Closed :=
  checkCertificate_sound cert_chunk1453 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1454 : Certificate := (P (P (P (P (P (P (P D (E D D)) D) (E (P (P (P D (E (P D D) D)) (E (P (P (P D D) D) (E (J 83 D) D)) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P D D) D) (E (P (P (P D (E (J 83 D) D)) D) D) D)) (E (P (P (P (P (P D D) (E (J 85 D) D)) D) D) (E (J 95 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P D D) (E (J 87 D) D)) D) (E (J 93 D) D)) D) D) (E (J 103 D) D)) (E (J 107 D) D)) D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 87 D) D)) D) D) D)) (E (P (P (P (P (P (P D (E (J 85 D) D)) D) (E (J 89 D) D)) D) D) (E (J 99 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 91 D) D)) D) (E (J 97 D) D)) D) D) (E (J 109 D) D)) (E (J 113 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 97 D) D)) D) D) (E (J 107 D) D)) D) (E (J 113 D) D)) D) D) (E (J 129 D) D)) (E (J 135 D) D)) D) (E (J 153 D) D)) D) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1454 : (State.search 2737 3456 59 4).Closed :=
  checkCertificate_sound cert_chunk1454 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1455 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D D) (E (J 89 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P D D) D) (E (J 97 D) D)) D) (E (J 105 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P D (E (J 93 D) D)) D) D) (E (J 101 D) D)) D) (E (J 109 D) D)) D) D) (E (J 123 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 103 D) D)) D) D) (E (J 111 D) D)) D) (E (J 119 D) D)) D) D) (E (J 137 D) D)) (E (J 143 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 119 D) D)) D) D) (E (J 133 D) D)) D) (E (J 145 D) D)) D) D) (E (J 169 D) D)) (E (J 181 D) D)) D) (E (J 213 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1455 : (State.search 145061 186624 61 3).Closed :=
  checkCertificate_sound cert_chunk1455 _ (by decide +kernel)

end OddValuation17
