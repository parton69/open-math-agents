import OddCofactor15.Certificate003
namespace OddCofactor15
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk32 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 57 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P D D) D) (E (J 65 D) D)) D) D) (E (J 77 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P D (E (J 63 D) D)) D) D) (E (J 71 D) D)) D) D) (E (J 85 D) D)) D) (E (J 101 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 71 D) D)) (E (J 75 D) D)) D) D) (E (J 87 D) D)) D) D) (E (J 109 D) D)) D) (E (J 139 D) D)) (E (J 163 D) D)) D) D)) D) D) (E (J 39 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 87 D) D)) (E (J 89 D) D)) D) (E (J 97 D) D)) D) D) (E (J 113 D) D)) (E (J 119 D) D)) D) D) (E (J 155 D) D)) D) D) (E (J 245 D) D)) D) (E (J 469 D) D)) (E (J 983 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk32 : (State.search 8281 10431 31 3).Closed :=
  checkCertificate_sound cert_chunk32 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk33 : Certificate := (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (P (P (P (P (P D D) (E (J 69 D) D)) (E (J 71 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 73 D) D)) D) D) (E (J 81 D) D)) (E (J 85 D) D)) D) D) (E (J 103 D) D)) D) D) (E (P D D) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 77 D) D)) (E (J 79 D) D)) D) (E (J 85 D) D)) D) D) (E (J 97 D) D)) (E (J 103 D) D)) D) D) (E (J 129 D) D)) D) D) (E (J 185 D) (E (J 201 D) D))) D) (E (P (P (P (P (P D (E (J 137 D) D)) D) D) (E (J 205 D) D)) D) D))) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 85 D) D)) (E (J 87 D) D)) D) (E (J 95 D) D)) D) D) (E (J 109 D) D)) (E (J 117 D) D)) D) D) (E (J 149 D) D)) D) D) (E (J 233 D) (E (J 259 D) D))) D) (E (J 425 D) (E (J 547 D) D))) (E (P (P (P (P (P (P (P D D) (E (J 165 D) D)) D) D) (E (J 269 D) D)) D) (E (J 563 D) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk33 : (State.search 539 684 41 3).Closed :=
  checkCertificate_sound cert_chunk33 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk34 : Certificate := (P (P (P (P (P (S (State.search 539 684 41 3) chunk33) D) (E (J 43 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 93 D) D)) D) (E (J 97 D) D)) D) D) (E (J 109 D) D)) (E (J 113 D) D)) D) (E (J 125 D) D)) D) D) (E (J 153 D) D)) (E (J 167 D) D)) D) D) (E (J 245 D) D)) D) D) (E (J 581 D) (E (J 783 D) D))) D)) (E (J 43 (P (P (P (P (P (P (P (P D (E (J 189 D) D)) D) D) (E (J 297 D) D)) D) D) (E (J 993 D) D)) D)) D))) D) D) (E (J 55 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 117 D) D)) (E (J 119 D) D)) D) (E (J 125 D) D)) (E (J 127 D) D)) D) (E (J 133 (P D D)) D)) D) D) D) (E (J 153 D) D)) D) D) (E (J 175 D) D)) D) (E (J 195 D) D)) D) D) (E (J 245 D) D)) (E (J 269 D) D)) D) (E (J 347 D) D)) D) D) (E (J 699 D) D)) (E (J 1131 D) D)) D)) (E (J 59 (P (P (P D D) D) (E (J 2363 D) D))) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk34 : (State.search 539 684 31 3).Closed :=
  checkCertificate_sound cert_chunk34 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk35 : Certificate := (P (P (P (P (S (State.search 539 684 31 3) chunk34) (E (J 63 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 129 D) D)) D) D) D) D) D) D) (E (J 149 D) D)) D) (E (J 155 D) D)) (E (J 159 D) D)) D) (E (J 169 D) D)) (E (J 175 D) D)) D) (E (J 189 D) D)) D) D) D) (E (J 229 D) D)) D) D) (E (J 281 D) D)) D) (E (J 337 D) D)) D) D) (E (J 517 D) D)) (E (J 643 D) D)) D) (E (J 1383 D) D)) D)) (E (J 67 (P D D)) D))) D) D) (E (J 143 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 385 D) D)) D) (E (J 395 D) D)) (E (J 401 D) D)) D) (E (J 415 D) D)) D) D) D) D) D) (E (J 465 D) D)) D) D) D) D) D) (E (J 535 D) D)) (E (J 549 D) D)) D) (E (J 583 D) D)) (E (J 603 D) D)) D) D) D) D) (E (J 729 D) D)) (E (J 763 D) D)) D) D) (E (J 895 D) D)) D) D) (E (J 1099 D) D)) D) (E (J 1309 D) D)) D) D) (E (J 1883 D) D)) D) D) (E (J 3577 D) D)) (E (J 5229 D) D)) D) D)) (E (J 195 D) (E (J 199 D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk35 : (State.search 539 684 23 3).Closed :=
  checkCertificate_sound cert_chunk35 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk36 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D (E (J 75 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P D D) (E (J 83 D) D)) (E (J 85 D) D)) D) (E (J 91 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P D D) (E (J 87 D) D)) (E (J 89 D) D)) D) (E (J 97 D) D)) D) D) (E (J 113 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 103 D) D)) (E (J 109 D) D)) D) (E (J 119 D) D)) D) D) (E (J 143 D) D)) (E (J 155 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 121 D) D)) D) D) (E (J 137 D) D)) (E (J 145 D) D)) D) (E (J 165 D) D)) D) D) (E (J 217 D) D)) (E (J 247 D) D)) D) D) (E (J 465 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk36 : (State.search 5929 7581 47 3).Closed :=
  checkCertificate_sound cert_chunk36 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk37 : Certificate := (P (P (P (P (P (P (P (P (P (S (State.search 5929 7581 47 3) chunk36) D) (E (J 51 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 143 D) D)) D) (E (J 157 D) D)) D) D) (E (J 189 D) D)) (E (J 203 D) D)) D) (E (J 245 D) D)) D) D) (E (J 377 D) D)) (E (J 477 D) D)) D) D) (E (J 4741 D) D))) D)) (E (J 55 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 171 D) D)) D) (E (J 191 D) D)) D) D) (E (J 239 D) D)) (E (J 263 D) D)) D) (E (J 335 D) D)) D) D) (E (J 651 D) D)) (E (J 1011 D) D)) D)) D)) D) (E (J 65 (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 247 D) D)) D) D) (E (J 307 D) D)) D) (E (J 377 D) D)) D) D) (E (J 617 D) D)) (E (J 807 D) D)) D) (E (J 2443 D) D))) D)) D) D) (E (J 97 D) D)) (E (J 123 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk37 : (State.search 5929 7581 29 3).Closed :=
  checkCertificate_sound cert_chunk37 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk38 : Certificate := (P (P (P (S (State.search 49 57 17 4) chunk28) D) (E (J 15 (S (State.search 637 798 17 3) chunk31)) (E (J 17 (P (P (P (P (P (P (S (State.search 8281 10431 31 3) chunk32) (E (J 43 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 91 D) D)) D) (E (J 95 D) D)) D) D) (E (J 107 D) D)) (E (J 111 D) D)) D) (E (J 123 D) D)) D) D) (E (J 149 D) D)) (E (J 161 D) D)) D) D) (E (J 233 D) D)) D) D) (E (J 523 D) D)) D)) D)) D) D) (E (J 69 (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 319 D) D)) D) D) (E (J 429 D) D)) D) (E (J 579 D) D)) D) D) (E (J 1431 D) D)) (E (J 3145 D) D))) (E (J 79 D) D))) D) (E (J 179 D) (E (J 339 D) D)))) (E (J 17 (P (P (P (P (P (P (P D (E (J 39 D) D)) (E (J 43 D) D)) D) D) (E (J 71 D) D)) D) (E (J 193 D) D))) (E (J 17 D) D))))) (E (J 19 (P (S (State.search 539 684 23 3) chunk35) D)) (E (J 23 (P (P (S (State.search 5929 7581 29 3) chunk37) D) D)) (E (J 23 (P (P (P (P (P (P (P D (E (J 67 D) D)) D) D) (E (J 105 D) D)) (E (J 135 D) D)) D) D)) (E (J 23 D) D)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk38 : (State.search 49 57 11 4).Closed :=
  checkCertificate_sound cert_chunk38 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk39 : Certificate := (P (P (P (P (P D D) D) (E (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (J 39 D) D)) D)) D) D) (E (P (P D D) D) D))) D) (E (P (P (P (P (P (P (P D D) (E (P (P (P D (E (J 41 D) D)) D) D) D)) (E (P (P (P (P (P D D) (E (J 45 D) D)) D) D) (E (J 59 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 51 (P D (E D D))) D)) D) (E (J 57 D) D)) (E (J 61 (P D D)) D)) D) (E (J 73 D) D)) D) D) (E (J 119 D) (E (J 135 D) D))) (E (J 161 D) (E (J 197 D) D))) D) D) (E (J 25 (P (P (P (P D D) (E (J 153 D) D)) (E (J 227 D) D)) D)) D))) D) (E (P (P (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (J 69 D) D)) D)) D) D) (E (J 25 (P (P (P (P (P (P D (E (J 93 D) D)) D) D) (E (J 175 D) D)) (E (J 279 D) D)) D)) D)) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk39 : (State.search 343 400 19 4).Closed :=
  checkCertificate_sound cert_chunk39 _ (by decide +kernel)

end OddCofactor15
