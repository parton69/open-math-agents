import OddValuation17.Certificate007

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk64 : Certificate := (E (J 25 (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 55 D) (E (J 57 D) D))) D) D) (E (J 63 D) (E (J 65 D) (E (J 65 D) D)))) D) (E (J 73 D) (E (J 75 D) (E (J 75 D) D)))) (E (J 79 D) (E (J 83 D) (E (J 83 D) D)))) D) (E (J 99 D) (E (J 107 D) (E (J 107 D) D)))) D) D) (E (J 201 D) (E (J 251 D) (E (J 253 D) D)))) (E (J 353 D) (E (J 593 D) (E (J 609 D) D)))) D)) (E (J 27 (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 61 D) (E (J 63 D) D))) D) D) (E (J 71 D) (E (J 73 D) D))) D) (E (J 83 D) (E (J 87 D) D))) (E (J 91 D) (E (J 97 D) D))) D) (E (J 121 D) (E (J 133 D) D))) D) D) (E (J 315 D) (E (J 461 D) D))) (E (J 979 D) D))) (E (J 27 (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 61 D) D)) D) D) (E (J 71 (P D (E D D))) D)) D) (E (J 83 D) D)) (E (J 93 D) D)) D) (E (J 121 D) D)) D) D) (E (J 323 D) D)) (E (J 1059 D) D))) (E (J 27 (P D (E (J 1063 D) D))) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk64 : (State.power 833 1026 23 1 2).Closed :=
  checkCertificate_sound cert_chunk64 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk65 : Certificate := (E (J 35 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 75 D) (E (J 77 D) D))) D) D) (E (J 85 D) (E (J 87 D) D))) (E (J 89 D) (E (J 91 D) D))) D) D) (E (J 107 D) (E (J 111 D) (E (J 111 D) D)))) D) D) (E (J 143 D) (E (J 153 D) (E (J 153 D) D)))) D) (E (J 199 D) (E (J 223 D) (E (J 223 D) D)))) (E (J 255 D) (E (J 301 D) (E (J 301 D) D)))) D) (E (J 751 D) (E (J 1611 D) (E (J 1663 D) D))))) (E (J 37 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 85 D) D)) (E (J 87 D) D)) D) (E (J 95 D) (E (J 97 D) D))) D) D) (E (J 109 D) (E (J 113 D) D))) (E (J 117 D) (E (J 121 D) D))) D) D) (E (J 149 D) (E (J 157 D) D))) D) D) (E (J 231 D) (E (J 257 D) D))) D) (E (J 419 D) (E (J 539 D) D))) (E (J 785 D) (E (J 1443 D) D))) D)) (E (J 39 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 85 D) D)) (E (J 89 D) D)) D) (E (J 95 D) D)) D) D) (E (J 111 D) D)) (E (J 119 D) D)) D) D) (E (J 153 D) D)) D) D) (E (J 239 D) D)) D) (E (J 445 D) D)) (E (J 881 D) D))) (E (J 39 D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk65 : (State.power 833 1026 19 1 2).Closed :=
  checkCertificate_sound cert_chunk65 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk66 : Certificate := (P (P (P (P (P (P (P (P D (E (P D D) (E (P D D) D))) D) D) (E (P (P (P (P (P (P D (E (J 47 D) (E (J 47 D) D))) (E (J 49 D) (E (J 51 D) D))) D) (E (J 57 D) (E (J 59 D) D))) D) D) (E (P (P (P (P (P (P (P D D) (E (J 49 D) D)) (E (J 51 D) D)) D) (E (J 59 D) D)) D) D) D))) (E (P (P (P (P (P (P (P (P D D) (E (J 51 D) (E (J 53 D) D))) (E (J 55 D) (E (J 57 D) D))) D) (E (J 65 D) (E (J 67 D) D))) D) D) (E (J 95 D) (E (J 107 D) D))) (E (P (P (P (P (P (P (P (P (P D (E (J 49 D) D)) D) (E (J 55 D) D)) (E (J 59 D) D)) D) (E (J 69 D) D)) D) D) (E (J 107 D) D)) D))) D) D) (E (J 29 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D (E (J 61 D) D))) D) D) (E (J 67 D) (E (J 69 D) D))) D) D) (E (J 81 D) (E (J 83 D) D))) D) (E (J 95 D) (E (J 99 D) D))) (E (J 107 D) (E (J 113 D) D))) D) (E (J 147 D) (E (J 163 D) D))) D) D) (E (J 581 D) (E (J 1399 D) D)))) (E (J 31 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 65 D) D)) (E (J 67 D) D)) D) D) (E (J 77 D) D)) D) D) (E (J 93 D) D)) D) (E (J 115 D) D)) (E (J 131 D) D)) D) (E (J 199 D) D)) D) D)) (E (J 31 (P D D)) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk66 : (State.search 14161 17499 23 3).Closed :=
  checkCertificate_sound cert_chunk66 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk67 : Certificate := (E (J 39 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 81 D) D)) D) D) (E (J 89 D) D)) (E (J 93 D) (E (J 95 D) D))) D) (E (J 101 D) (E (J 103 D) D))) D) D) (E (J 117 D) (E (J 121 D) D))) (E (J 125 D) (E (J 131 D) D))) D) D) (E (J 165 D) (E (J 175 D) D))) D) D) (E (J 271 D) (E (J 309 D) D))) D) (E (J 571 D) (E (J 819 D) D))) (E (J 1563 D) (E (J 17049 D) D)))) (E (J 43 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 91 D) D)) D) D) (E (J 99 D) D)) D) (E (J 105 D) D)) D) D) (E (J 117 D) D)) (E (J 123 D) D)) D) (E (J 137 D) D)) D) D) (E (J 171 D) D)) (E (J 189 D) D)) D) D) (E (J 293 D) D)) D) D) (E (J 947 D) D)) D)) (E (J 45 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk67 : (State.power 14161 17499 19 1 2).Closed :=
  checkCertificate_sound cert_chunk67 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk68 : Certificate := (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P (P D (E (J 47 D) D)) (E (J 49 D) D)) D) (E (J 57 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 53 D) D)) (E (J 55 D) D)) D) (E (J 65 D) D)) D) D) (E (J 97 D) (E (J 109 D) D))) (E (P D (E (J 111 D) D)) D))) D) D) (E (J 29 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 61 D) D)) D) D) (E (J 69 D) D)) D) D) (E (J 81 D) D)) D) (E (J 97 D) D)) (E (J 109 D) D)) D) (E (J 151 D) D)) D) D) (E (J 653 D) (E (J 1913 D) D)))) (E (J 31 (P (P (P D (E (J 207 D) D)) D) D)) D))) D) (E (J 39 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 83 D) D)) D) D) (E (J 91 D) D)) (E (J 95 D) D)) D) (E (J 103 D) D)) D) D) (E (J 121 D) D)) (E (J 129 D) D)) D) D) (E (J 171 D) D)) D) D) (E (J 285 D) D)) D) (E (J 643 D) D)) (E (J 2233 D) D))) (E (J 45 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk68 : (State.search 240737 297540 19 3).Closed :=
  checkCertificate_sound cert_chunk68 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk69 : Certificate := (P (P (P (P (P D D) (E (P (P (P D (E (P D (E (J 35 D) (E (J 37 D) (E (J 37 D) D)))) (E (P (P D D) (E (J 37 D) (E (J 37 D) D))) (E (P (P D D) (E (J 37 D) D)) D)))) D) D) (E (P (P (P (P D (E D (E (P D D) D))) (E (P (P D D) (E (J 37 D) (E (J 39 D) D))) (E (P (P D D) (E (J 39 D) D)) D))) D) D) (E (P (P (P (P D (E D D)) (E (P (P D D) (E (J 37 D) D)) D)) D) D) D)))) D) (S (State.power 49 57 19 1 3) chunk62)) (E (P (P (P (P (P (S (State.search 833 1026 29 3) chunk63) D) D) (S (State.power 833 1026 23 1 2) chunk64)) D) (S (State.power 833 1026 19 1 2) chunk65)) (E (P (P (S (State.search 14161 17499 23 3) chunk66) D) (S (State.power 14161 17499 19 1 2) chunk67)) (E (S (State.search 240737 297540 19 3) chunk68) (E (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (J 57 D) D)) D) D) D)) (E (P (P (P (P D (E (J 65 D) D)) D) D) (E (J 97 D) D)) D)) D) D) (E (J 29 (P (P (P (P (P (P D (E (J 109 D) D)) D) (E (J 151 D) D)) D) D) (E (J 657 D) D))) D)) D) (E (J 39 (P (P (P D D) (E (J 647 D) D)) (E (J 2291 D) D))) D)) D)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk69 : (State.search 49 57 17 4).Closed :=
  checkCertificate_sound cert_chunk69 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk70 : Certificate := (P (P (P (P (P D D) (E (P (P (P D D) (E (J 55 D) (E (J 55 D) (E (J 55 D) D)))) D) (E (P (P (P (P D D) D) (E (J 55 D) (E (J 57 D) D))) D) (E (P (P (P (P D D) D) (E (J 55 D) D)) D) D)))) (E (P (P (P (P (P D D) D) (E (J 57 D) (E (J 59 D) (E (J 59 D) D)))) D) (E (J 65 D) (E (J 67 D) (E (J 67 D) D)))) (E (P (P (P (P (P D D) D) (E (J 59 D) (E (J 61 D) D))) D) (E (J 67 D) (E (J 71 D) D))) (E (P (P (P (P (P D D) D) (E (J 59 D) D)) D) (E (J 67 D) D)) D)))) D) (E (P (P (P (P (P (P (P (P (P D D) (E (J 59 D) (E (J 59 D) D))) D) D) (E (J 67 D) (E (J 71 D) (E (J 71 D) D)))) D) (E (J 79 D) (E (J 81 D) (E (J 81 D) D)))) (E (J 85 D) (E (J 91 D) (E (J 91 D) D)))) D) (E (P (P (P (P (P (P (P (P (P D D) (E (J 61 D) (E (J 63 D) D))) D) D) (E (J 71 D) (E (J 73 D) D))) D) (E (J 83 D) (E (J 87 D) D))) (E (J 91 D) (E (J 97 D) D))) D) (E (P (P (P (P (P (P (P (P (P D D) (E (J 61 D) D)) D) D) (E (J 71 D) D)) D) (E (J 83 D) D)) (E (J 91 D) D)) D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk70 : (State.search 637 798 37 3).Closed :=
  checkCertificate_sound cert_chunk70 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk71 : Certificate := (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 69 D) (E (J 71 D) D))) (E (J 73 D) (E (J 73 D) D))) D) D) (E (J 83 D) (E (J 87 D) D))) D) D) (E (J 105 D) (E (J 109 D) (E (J 109 D) D)))) D) (E (J 131 D) (E (J 141 D) (E (J 141 D) D)))) (E (J 153 D) (E (J 169 D) (E (J 169 D) D)))) D) (E (J 255 D) (E (J 311 D) (E (J 313 D) D)))) D) D) (E (J 33 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 75 D) D)) (E (J 77 D) D)) D) D) (E (J 91 D) (E (J 95 D) D))) D) D) (E (J 117 D) (E (J 123 D) D))) D) (E (J 151 D) (E (J 165 D) D))) (E (J 181 D) (E (J 203 D) D))) D) (E (J 343 D) (E (J 453 D) D))) D)) (E (J 33 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 75 D) D)) (E (J 77 D) D)) D) D) (E (J 91 D) D)) D) D) (E (J 117 D) D)) D) (E (J 151 D) D)) (E (J 183 D) D)) D) (E (J 345 D) D)) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk71 : (State.power 637 798 31 1 2).Closed :=
  checkCertificate_sound cert_chunk71 _ (by decide +kernel)

end OddValuation17
