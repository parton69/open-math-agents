import OddValuation17.Certificate013

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk112 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 235 D) D)) D) (E (J 239 D) D)) (E (J 241 D) D)) D) (E (J 245 D) D)) D) D) D) D) D) (E (J 261 D) D)) D) D) D) D) D) (E (J 283 D) D)) (E (J 287 D) D)) D) (E (J 295 D) D)) (E (J 301 D) D)) D) D) D) D) (E (J 329 D) D)) (E (J 335 D) D)) D) D) (E (J 359 D) D)) D) D) (E (J 387 D) D)) D) (E (J 411 D) D)) D) D) (E (J 455 D) D)) D) D) (E (J 513 D) D)) (E (J 537 D) D)) D) D) D) D) (E (J 725 D) D)) (E (J 785 D) D)) D) D) (E (J 1061 D) D)) D) (E (J 1421 D) D)) D) D) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk112 : (State.search 84721 112000 119 2).Closed :=
  checkCertificate_sound cert_chunk112 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk113 : Certificate := (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P (P D (E (J 61 D) D)) D) D) (E (J 67 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 65 D) D)) (E (J 69 D) D)) D) D) (E (J 79 D) D)) D) D) (E (J 97 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 71 D) D)) (E (J 73 D) D)) D) D) (E (J 85 D) D)) D) D) (E (J 109 D) D)) D) (E (J 137 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 73 D) D)) D) (E (J 77 D) D)) D) D) (E (J 87 D) D)) (E (J 91 D) D)) D) D) (E (J 111 D) D)) D) D) (E (J 151 D) D)) D) (E (J 213 D) D)) (E (J 277 D) (E (J 331 D) D))) D) (E (P (P (P D (E (J 251 D) D)) (E (J 347 D) D)) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk113 : (State.search 57967 73200 37 3).Closed :=
  checkCertificate_sound cert_chunk113 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk114 : Certificate := (P (P (P (P (P (S (State.search 57967 73200 37 3) chunk113) D) D) (E (J 43 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 93 D) D)) D) (E (J 99 D) D)) D) D) (E (J 111 D) D)) (E (J 115 D) D)) D) (E (J 127 D) D)) D) D) (E (J 157 D) D)) (E (J 171 D) D)) D) D) (E (J 255 D) D)) D) D) (E (J 641 D) D)) D)) (E (J 45 (P (P D D) (E (J 1815 D) D))) D))) (E (J 47 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) D) (E (J 107 D) D)) D) D) (E (J 117 D) D)) D) (E (J 127 D) D)) D) D) (E (J 145 D) D)) (E (J 153 D) D)) D) (E (J 177 D) D)) D) D) (E (J 237 D) D)) (E (J 273 D) D)) D) D) (E (J 565 D) D)) D) D)) (E (J 51 D) D))) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk114 : (State.search 57967 73200 27 3).Closed :=
  checkCertificate_sound cert_chunk114 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk115 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P D D) D) (E (J 69 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P D (E (J 71 D) D)) D) D) (E (J 81 D) D)) D) D) (E (J 101 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P D (E (J 73 D) D)) (E (J 77 D) D)) D) D) (E (J 89 D) D)) D) D) (E (J 113 D) D)) D) (E (J 145 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 91 D) D)) (E (J 95 D) D)) D) D) (E (J 117 D) D)) D) D) (E (J 161 D) D)) D) (E (J 233 D) D)) (E (J 315 D) D)) D) D)) D) D) (E (J 43 (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 135 D) D)) D) D) (E (J 169 D) D)) (E (J 185 D) D)) D) D) (E (J 285 D) D)) D) D) (E (J 879 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk115 : (State.search 753571 952000 31 3).Closed :=
  checkCertificate_sound cert_chunk115 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk116 : Certificate := (E (J 17 (P (P (P (P (S (State.search 57967 73200 27 3) chunk114) D) (E (J 83 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 171 D) D)) D) (E (J 175 D) D)) D) D) (E (J 183 D) D)) D) D) (E (J 191 D) D)) (E (J 195 D) D)) D) D) D) D) (E (J 215 D) D)) (E (J 221 D) D)) D) D) (E (J 237 D) D)) D) (E (J 253 D) D)) D) D) D) D) D) D) (E (J 333 D) D)) D) (E (J 375 D) D)) (E (J 399 D) D)) D) (E (J 467 D) D)) (E (J 513 D) D)) D) (E (J 647 D) D)) D) D) D) (E (J 1593 D) D)) D) D)) (E (J 99 D) D))) D) (E (J 325 D) (E (J 2275 D) (E (J 3321 D) D))))) (E (J 17 (P (P (P (P (P (P (S (State.search 753571 952000 31 3) chunk115) (E (J 49 (P (P (P (P (P (P (P (P (P (P D D) (E (J 191 D) D)) D) D) (E (J 265 D) D)) (E (J 309 D) D)) D) D) (E (J 743 D) D)) D)) D)) D) D) (E (J 87 D) (E (J 103 D) D))) D) (E (J 377 D) (E (J 52995 D) D)))) (E (J 17 (P (P (P (P (P D D) D) (E (J 87 D) D)) D) (E (J 381 D) D))) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk116 : (State.power 343 400 13 2 3).Closed :=
  checkCertificate_sound cert_chunk116 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk117 : Certificate := (P (P (P (S (State.search 343 400 19 4) chunk104) (E (P (P (S (State.search 5831 7200 23 3) chunk105) D) (S (State.power 5831 7200 19 1 2) chunk106)) (E (P (P (S (State.search 99127 122800 23 3) chunk107) D) (E (J 43 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 97 D) D)) D) (E (J 103 D) D)) D) D) (E (J 115 D) D)) (E (J 121 D) D)) D) (E (J 135 D) D)) D) D) (E (J 167 D) D)) (E (J 183 D) D)) D) D) (E (J 281 D) D)) D) D) (E (J 847 D) D)) D)) (E (J 49 (P (P (P (P D D) D) (E (J 1095 D) D)) D)) (E (J 49 D) D)))) (S (State.power 343 400 17 3 3) chunk108)))) D) (E (J 15 (P (P (P (P (P (P (S (State.search 4459 5600 29 3) chunk110) D) D) (S (State.power 4459 5600 23 1 2) chunk111)) D) (E (J 115 (P (S (State.search 84721 112000 119 2) chunk112) D)) (E (J 167 D) (E (J 171 D) (E (J 171 D) D))))) (E (J 371 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 1907 D) D)) (E (J 1943 D) D)) D) (E (J 2017 D) D)) D) D) D) (E (J 2189 D) D)) D) D) (E (J 2343 D) D)) D) (E (J 2461 D) D)) D) D) (E (J 2667 D) D)) (E (J 2747 D) D)) D) D) D) D) (E (J 3235 D) D)) (E (J 3357 D) D)) D) D) D) D) (E (J 4173 D) D)) D) D) D) (E (J 5237 D) D)) D) (E (J 6029 D) D)) D) D) D) (E (J 8757 D) D)) D) D) (E (J 13507 D) D)) D) (E (J 21483 D) D)) D) D) (E (J 237163 D) D))) D))) (S (State.power 343 400 13 2 3) chunk116)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk117 : (State.search 343 400 13 4).Closed :=
  checkCertificate_sound cert_chunk117 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk118 : Certificate := (P (P (P (P (P (P (P (P D (E (P D D) (E (P (P D D) D) D))) (E (P (P (P D D) D) (E (J 71 D) (E (J 73 D) D))) (E (P (P (P D D) D) (E (J 73 D) D)) D))) D) D) (E (P (P (P (P (P (P (P (P D D) (E (J 73 D) (E (J 75 D) D))) D) D) (E (J 83 D) (E (J 85 D) D))) (E (J 87 D) (E (J 89 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 75 D) D)) D) D) (E (J 85 D) D)) (E (J 89 D) D)) D) D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 81 D) (E (J 83 D) D))) (E (J 83 D) (E (J 85 D) D))) D) (E (J 89 D) (E (J 91 D) D))) D) D) (E (J 103 D) (E (J 107 D) D))) (E (J 109 D) (E (J 113 D) D))) D) D) (E (J 139 D) (E (J 145 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 83 (P D D)) D)) (E (J 87 D) D)) D) (E (J 93 D) D)) D) D) (E (J 109 D) D)) (E (J 115 D) D)) D) D) (E (J 147 D) D)) D) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk118 : (State.search 3773 4800 47 3).Closed :=
  checkCertificate_sound cert_chunk118 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk119 : Certificate := (E (J 43 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 91 D) (E (J 93 D) D))) D) (E (J 97 D) (E (J 99 D) D))) D) D) (E (J 107 D) (E (J 111 D) D))) (E (J 113 D) (E (J 115 D) D))) D) (E (J 125 D) (E (J 127 D) D))) D) D) (E (J 151 D) (E (J 157 D) D))) (E (J 165 D) (E (J 173 D) D))) D) D) (E (J 241 D) (E (J 263 D) D))) D) D) (E (J 559 D) (E (J 745 D) D))) D)) (E (J 43 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 97 D) D)) D) (E (J 103 D) D)) D) D) (E (J 115 D) D)) (E (J 121 D) D)) D) (E (J 133 D) D)) D) D) (E (J 167 D) D)) (E (J 183 D) D)) D) D) (E (J 279 D) D)) D) D) (E (J 829 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk119 : (State.power 3773 4800 41 1 2).Closed :=
  checkCertificate_sound cert_chunk119 _ (by decide +kernel)

end OddValuation17
